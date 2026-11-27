"""Independent diagonal, raw-hypersurface and published Martin checks."""

import argparse
from concurrent.futures import ProcessPoolExecutor
from math import factorial
import re

from .census import CERT, ROOT, make_boundary, read_json, write_json
from .diagonals import central, ghost
from .graphs import decompletion, symanzik
from .lifts import characteristic
from .martin import martin, martin_diagonal, pairings
from .pointcount import executable, point_counts
from .reduction import terms_on


def diagonal_row(job):
    name, row = job
    n = len(row["active"])
    powers = {
        p**j - 1
        for q in row["c2"]
        for p, s in [characteristic(int(q))]
        for j in range(1, s + 1)
    }
    values = {str(r): central(n, row["terms"], r) for r in sorted(powers)}
    for q, res in row["c2"].items():
        p, s = characteristic(int(q))
        seq = [values[str(p**j - 1)] for j in range(1, s + 1)]
        assert -ghost(seq) % int(q) == res, (name, row["orbit"], q, seq, res)
    return dict(id=name, v=row["orbit"][0], central=values)


def make_diagonals(workers):
    jobs = [
        (g["id"], r)
        for g in read_json("census.json")
        for r in g["rows"]
        if r["method"] == "brown"
    ]
    executable("diagonal.cpp")
    with ProcessPoolExecutor(max_workers=workers) as pool:
        result = list(pool.map(diagonal_row, jobs, chunksize=1))
    write_json(CERT / "denominator-diagonals.json", result)


def published():
    path = ROOT / "references/2304.05299_src/anc/Martin4.txt"
    pattern = r"^Martin(\d+)\[(\d+),(\d+)\]:=(\d+)(?:\*(\d+)\^(\d+))?;$"
    return {
        (int(loops), int(k), int(r)): int(a) * int(b or 1) ** int(e or 0)
        for r, loops, k, a, b, e in re.findall(pattern, path.read_text(), re.M)
    }


def martin_row(job):
    graph, values = job
    name, n, edges = graph["id"], graph["n"], graph["edges"]
    loops = n - 2
    for key, value in values.items():
        assert martin(n, edges, int(key)) == value, (name, key)
    diagonal_r = [1]
    if loops <= 4:
        diagonal_r += [2, 3] if loops == 3 else [2]
    for r in diagonal_r:
        assert martin_diagonal(n, edges, r) == values[str(r)]
    full = {}
    for key, m in values.items():
        r = int(key)
        d, rem = divmod(factorial(2 * r) * m, factorial(r) ** (2 * loops))
        assert rem == 0
        full[key] = d
    pairings.cache_clear()
    return dict(
        id=name,
        source_M=values,
        transition_r=list(map(int, values)),
        tree_diagonal_r=diagonal_r,
        full_diagonals=full,
    )


def make_martin(workers=1):
    ref = published()
    jobs = []
    for graph in read_json("graphs.json")["graphs"]:
        name = graph["id"]
        if not name.startswith("P"):
            assert martin(graph["n"], graph["edges"]) == martin_diagonal(
                graph["n"], graph["edges"]
            )
            continue
        loops, k = map(int, name[1:].split(","))
        values = {
            str(r): m for (a, b, r), m in sorted(ref.items()) if (a, b) == (loops, k)
        }
        jobs.append((graph, values))
    with ProcessPoolExecutor(max_workers=workers) as pool:
        rows = list(pool.map(martin_row, jobs, chunksize=1))
    write_json(CERT / "martin.json", rows)


def raw_checks():
    rows = []
    for g in read_json("graphs.json")["graphs"]:
        name, n, edges = g["id"], g["n"], g["edges"]
        if n > 8:
            continue
        table = next(t for t in read_json("census.json") if t["id"] == name)
        for r in table["rows"]:
            v = r["orbit"][0]
            vs, es = decompletion(n, edges, v)
            f = symanzik(vs, es)
            qs = [2, 3, 4] + ([8, 9] if n <= 6 else [])
            counts = point_counts(len(es), terms_on(f, list(range(len(es)))), qs)
            for q, c in counts.items():
                assert c % int(q) ** 2 == 0 and c // int(q) ** 2 % int(q) == r["c2"][q]
            rows.append(dict(id=name, v=v, counts=counts))
    write_json(CERT / "raw.json", rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("what", choices=["diagonals", "martin", "raw", "boundary"])
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    if args.what == "diagonals":
        make_diagonals(args.workers)
    if args.what == "martin":
        make_martin(args.workers)
    if args.what == "raw":
        raw_checks()
    if args.what == "boundary":
        make_boundary()
