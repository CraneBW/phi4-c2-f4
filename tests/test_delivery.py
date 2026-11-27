import os
import re
import shutil
import subprocess
import unicodedata

from src.audit import manifest
from src.census import ROOT, read_json
from src.diagonals import central, ghost
from src.lifts import characteristic
from src.pointcount import point_counts


def test_proof_hygiene_and_published_tables():
    data = (ROOT / "docs/PROOF_NOTES.md").read_bytes()
    document = data.decode("utf-8")
    assert document.endswith("\n")
    assert all(
        c == "\n" or unicodedata.category(c) not in ("Cc", "Cf") for c in document
    )
    assert "\ufffd" not in document and "$" not in document
    assert r"\n\n" not in document
    delimiter = None
    level = 0
    closing = {r"\(": r"\)", r"\[": r"\]"}
    for match in re.finditer(r"\\[()[\]]|(?<!\\)[{}]", document):
        token = match.group()
        if token in closing:
            assert delimiter is None
            delimiter = closing[token]
        elif token in closing.values():
            assert token == delimiter and level == 0
            delimiter = None
        elif delimiter and token == "{":
            level += 1
        elif delimiter:
            level -= 1
            assert level >= 0
    assert delimiter is None and level == 0
    table = read_json("census.json")
    graphs = read_json("graphs.json")["graphs"]
    seen = set()
    for line in document.splitlines():
        if not line.startswith("| P8,"):
            continue
        name, o, m, *actual = [part.strip() for part in line.strip("|").split("|")]
        g = next(r for r in table if r["id"] == name)
        assert name not in seen and len(g["rows"]) == int(o) and g["M1"] == int(m)
        seen.add(name)
        for row in g["rows"]:
            assert list(map(int, actual)) == [
                row["c2"][i] for i in ("2", "4", "8", "9", "16")
            ]
    assert len(seen) == 41
    for n in range(5, 13):
        part = [t for g, t in zip(graphs, table, strict=True) if g["n"] == n]
        line = f"| {n} | {len(part)} | {sum(len(t['rows']) for t in part)} | {sum(t['primitive'] for t in part)} |"
        assert line in document
    assert sum(len(t["rows"]) for t in table) == 349
    assert sum("25" in r["c2"] for t in table for r in t["rows"]) == 323
    sequences = read_json("martin.json")
    assert sum(len(row["transition_r"]) for row in sequences) == 538
    assert (
        sum(
            len(row["transition_r"]) for row in sequences if row["id"].startswith("P8,")
        )
        == 328
    )
    for group in read_json("diagonal-obstructions.json"):
        rows = group["graphs"]
        latex = ",".join("P_{" + r["id"][1:] + "}" for r in rows)
        digits = ",".join(map(str, rows[0]["diagonals"][1:]))
        residues = ",".join(str(r["c2"]) for r in rows)
        assert (
            f"| {group['q']} | " + r"\(" + latex + r"\)" + f" | {digits} | {residues} |"
            in document
        )
    assert all(name in document for name in manifest())


def test_ten_loop_direct_cross_checks():
    roots = read_json("high-loop-direct.json")
    assert {x["witness"]["orbit"][0] for x in roots} == {0, 10}
    large = next(t for t in read_json("census.json") if t["id"] == "P10,330")
    for item in roots:
        row = item["witness"]
        n = len(row["active"])
        reference = next(r for r in large["rows"] if r["orbit"] == row["orbit"])
        assert row["d3_diagonal"] == reference["d3_diagonal"]
        assert row["counts"] == point_counts(
            n, row["terms"], list(map(int, row["counts"]))
        )
        assert row["c2"] == {
            q: (-1) ** (3 + len(row["order"])) * c % int(q)
            for q, c in row["counts"].items()
        }
        assert all(reference["c2"][q] == c for q, c in row["c2"].items())
        for q, c in row["c2"].items():
            p, s = characteristic(int(q))
            b = [item["central"][str(p**j - 1)] for j in range(1, s + 1)]
            assert -ghost(b) % int(q) == c
        assert item["central"]["7"] == central(n, row["terms"], 7)


def test_lean_build_and_axiom_audit():
    project = ROOT / "lean"
    assert (
        project / "lean-toolchain"
    ).read_text().strip() == "leanprover/lean4:v4.36.0"
    toolchain = ROOT.parent / ".elan/toolchains/leanprover--lean4---v4.36.0/bin"
    env = {**os.environ, "PATH": str(toolchain) + os.pathsep + os.environ["PATH"]}
    lake = shutil.which("lake", path=env["PATH"])
    assert lake
    exported = set()
    for file in (project / "Phi4").glob("*.lean"):
        source = file.read_text()
        assert not re.search(
            r"\b(sorry|admit|axiom|native_decide)\b|Classical\.choice|Lean\.ofReduceBool",
            source,
        )
        exported.update(
            "Phi4." + m for m in re.findall(r"^theorem\s+(\w+)", source, re.M)
        )
    audit = (project / "Audit.lean").read_text()
    assert set(re.findall(r"^#print axioms (\S+)$", audit, re.M)) == exported

    def run(*args):
        result = subprocess.run(
            [lake, *args],
            cwd=project,
            env=env,
            capture_output=True,
            text=True,
            check=True,
        )
        text = result.stdout + result.stderr
        assert "warning:" not in text.lower()
        return text

    run("build")
    report = run("env", "lean", "Audit.lean")
    audited = set()
    for line in report.splitlines():
        m = re.fullmatch(
            r"'(Phi4\.\w+)' (?:does not depend on any axioms|depends on axioms: \[(.*?)\])",
            line,
        )
        assert m, line
        if m[2]:
            assert set(m[2].split(", ")) <= {"propext", "Quot.sound"}
        audited.add(m[1])
    assert audited == exported
