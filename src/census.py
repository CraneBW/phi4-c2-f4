"""Rebuild or replay every census row, retaining the actual integer denominator and affine count."""

import argparse
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
import json
import os
from tempfile import NamedTemporaryFile
from pathlib import Path
import re

import networkx as nx

from .graphs import (
    decompletion,
    orbit_partition,
    primitive,
    simple_regular,
    small_multigraphs,
    stars,
    symanzik,
)
from .dodgson import fifth
from .martin import martin
from .pointcount import executable, point_counts
from .reduction import denominator, terms_on

ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT / "certificates"
FIELDS = [2, 3, 4, 8, 9, 16]
SOURCE_HASH = "093d458994903b3b397f3ce3cd5cc9578221c065e5a6b3fb0947abf1b2ddce19"


def write_json(path, data):
    payload = json.dumps(data, separators=(",", ":"), ensure_ascii=False) + "\n"
    with NamedTemporaryFile(
        mode="w", encoding="utf-8", dir=path.parent, delete=False
    ) as tmp:
        temp_path = Path(tmp.name)
        try:
            tmp.write(payload)
            tmp.flush()
            os.replace(temp_path, path)
        finally:
            temp_path.unlink(missing_ok=True)


def read_json(name):
    return json.loads((CERT / name).read_text())


def graph_of(edges):
    g = nx.Graph()
    g.add_edges_from(edges)
    return g


def make_inputs(periods):
    raw = Path(periods).read_bytes()
    assert sha256(raw).hexdigest() == SOURCE_HASH
    entries = []
    indexed = {}
    wanted = {(9, 1), (9, 2), (9, 166), (10, 1), (10, 2), (10, 330)}
    for loops, k, spec in re.findall(
        rb"^Period\[(\d+),(\d+)\]:=\[\[(.*?)\]", raw, re.M
    ):
        loops, k = int(loops), int(k)
        if not (3 <= loops <= 8 or (loops, k) in wanted):
            continue
        edges = [
            [int(a) - 1, int(b) - 1] for a, b in re.findall(rb"\{(\d+), (\d+)\}", spec)
        ]
        assert len(edges) == 2 * (loops + 2)
        name = f"P{loops},{k}"
        entries.append(dict(id=name, n=loops + 2, edges=edges))
        indexed.setdefault(loops + 2, []).append((name, graph_of(edges)))
    for n in range(6, 11):
        extra = 0
        for edges in simple_regular(n):
            if n == 10 and not primitive(n, edges):
                continue
            if any(nx.is_isomorphic(graph_of(edges), g) for _, g in indexed[n]):
                continue
            extra += 1
            entries.append(dict(id=f"S{n},{extra}", n=n, edges=edges))
    # Replace one edge at each of two disjoint double triangles by two cross-edges.
    # This gives a nonsimple quartic graph with a 2-edge cut.
    edges = [
        (a + s, b + s)
        for s in (0, 3)
        for a, b in [(0, 1), (0, 2), (0, 2), (1, 2), (1, 2)]
    ]
    entries.append(dict(id="multi6-cut", n=6, edges=edges + [(0, 3), (1, 4)]))
    write_json(
        CERT / "graphs.json",
        dict(
            source="https://arxiv.org/src/1603.04289v2/anc/Periods",
            source_sha256=SOURCE_HASH,
            graphs=entries,
        ),
    )


def compute(job):
    graph, orbit = job
    n, edges, v = graph["n"], graph["edges"], orbit[0]
    if graph["id"] == "P10,330":
        from .families import double_triangle_row

        target = next(
            g for g in read_json("graphs.json")["graphs"] if g["id"] == "P8,37"
        )
        return double_triangle_row(graph, orbit, target, lambda o: compute((target, o)))
    choices = stars(n, edges, v)
    if not choices:
        vs, es = decompletion(n, edges, v)
        poly = symanzik(vs, es)
        terms = terms_on(poly, list(range(len(es))))
        data = point_counts(len(es), terms, FIELDS)
        assert all(c % int(q) ** 2 == 0 for q, c in data.items())
        return dict(
            orbit=orbit,
            method="raw",
            counts=data,
            c2={q: c // int(q) ** 2 % int(q) for q, c in data.items()},
        )

    def rank(w):
        if not w["terms"]:
            return (0, 0)
        degree = len(w["active"])
        for j in range(degree):
            if all(e[j] == 0 for _, e in w["terms"]):
                return (0, len(w["terms"]))
        return (degree, len(w["terms"]))

    first = 3 if graph["id"] == "P9,166" else 0
    witness = denominator(n, edges, v, first)
    for i in range(min(6, len(choices))):
        if rank(witness)[0] <= 5 or graph["id"] == "P8,41" or i == first:
            if rank(witness)[0] <= 5 or graph["id"] == "P8,41":
                break
            continue
        new = denominator(n, edges, v, i)
        if rank(new) < rank(witness):
            witness = new
    size = len(witness["active"])
    qs = FIELDS + ([25] if rank(witness)[0] <= 5 else [])
    counts = point_counts(size, witness["terms"], qs)
    r = 3 + len(witness["order"])
    c2 = {q: (-1) ** r * c % int(q) for q, c in counts.items()}
    bit = witness["d3_diagonal"] % 2
    assert c2["2"] == bit and c2["4"] == -bit % 4, (graph["id"], v, c2, bit)
    assert c2["16"] % 8 == (-bit) % 8
    return dict(orbit=orbit, method="brown", **witness, counts=counts, c2=c2)


def run(jobs, workers):
    if workers == 1:
        return list(map(compute, jobs))
    with ProcessPoolExecutor(max_workers=workers) as pool:
        return list(pool.map(compute, jobs, chunksize=1))


def make_table(workers, selected=None):
    inputs = read_json("graphs.json")["graphs"]
    entries = [g for g in inputs if not selected or g["id"] in selected]
    jobs = [
        (g, orbit) for g in entries for orbit in orbit_partition(g["n"], g["edges"])
    ]
    executable()
    rows = run(jobs, workers)
    table = []
    for g in entries:
        n, edges = g["n"], g["edges"]
        actual = [row for (gg, _), row in zip(jobs, rows) if gg["id"] == g["id"]]
        m = martin(n, edges)
        for row in actual:
            assert row["c2"]["4"] == -(m // 2 % 2) % 4
        table.append(dict(id=g["id"], primitive=primitive(n, edges), M1=m, rows=actual))
    return table


def make_boundary():
    entries = []
    for n in (4, 5):
        for edges in small_multigraphs(n, allow_loops=True):
            allowed = [v for v in range(n) if (v, v) not in edges]
            if not allowed:
                continue
            orbits = [o for o in orbit_partition(n, edges) if o[0] in allowed]
            rows = []
            for orbit in orbits:
                vs, es = decompletion(n, edges, orbit[0])
                poly = symanzik(vs, es)
                qs = [2, 3, 4, 8, 9]
                counts = point_counts(len(es), terms_on(poly, list(range(len(es)))), qs)
                assert all(c % int(q) ** 2 == 0 for q, c in counts.items())
                row = dict(
                    orbit=orbit,
                    counts=counts,
                    c2={q: c // int(q) ** 2 % int(q) for q, c in counts.items()},
                )
                if n == 5:
                    coefficient = None
                    if poly:
                        den = fifth(vs, es, range(5))
                        coefficient = int(den[(0, 0, 0, 0, 0, 1)])
                        assert den == den.context().gen(5) * coefficient
                    row["D5_coefficient"] = coefficient
                rows.append(row)
            entries.append(dict(n=n, edges=edges, M1=martin(n, edges), rows=rows))
    write_json(CERT / "boundary.json", entries)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--periods", help="extract and verify the original Panzer-Schnetz ancillary"
    )
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--boundary", action="store_true")
    parser.add_argument(
        "--output", type=Path, help="write a census table; accepts optional graph IDs"
    )
    parser.add_argument("ids", nargs="*")
    args = parser.parse_args()
    if args.periods:
        make_inputs(args.periods)
    if args.boundary:
        make_boundary()
    if args.output:
        write_json(args.output, make_table(args.workers, args.ids))
