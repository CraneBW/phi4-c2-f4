"""Replay witnesses against graph edge lists, and check integer tables and their SHA-256s."""

import argparse
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256

from .census import CERT, read_json, write_json
from .diagonals import ghost
from .graphs import (
    decompletion,
    mask_poly,
    orbit_partition,
    primitive,
    star_masks,
    stars,
    symanzik,
)
from .lifts import characteristic
from .martin import martin
from .pointcount import point_counts
from .reduction import reduce_pair, terms_on


def manifest():
    paths = sorted(p for p in CERT.glob("*.json") if p.name != "manifest.json")
    return {p.name: sha256(p.read_bytes()).hexdigest() for p in paths}


def check_table():
    graphs = read_json("graphs.json")["graphs"]
    table = read_json("census.json")
    diag = {
        (e["id"], e["v"]): e["central"] for e in read_json("denominator-diagonals.json")
    }
    assert [g["id"] for g in graphs] == [g["id"] for g in table]
    for g, t in zip(graphs, table):
        n, edges = g["n"], g["edges"]
        assert all(sum(e.count(i) for e in edges) == 4 for i in range(n))
        assert t["primitive"] == primitive(n, edges)
        assert t["M1"] == martin(n, edges)
        assert [r["orbit"] for r in t["rows"]] == orbit_partition(n, edges)
        for q in ("2", "3", "4", "8", "9", "16"):
            assert len({r["c2"][q] for r in t["rows"]}) == 1
        for row in t["rows"]:
            if row["method"] == "brown":
                nvars = len(row["active"])
                assert nvars == 2 * n - 7 - len(row["order"])
                assert all(len(e) == nvars and sum(e) == nvars for c, e in row["terms"])
                central = diag.pop((g["id"], row["orbit"][0]))
                for q, c in row["c2"].items():
                    p, s = characteristic(int(q))
                    b = [central[str(p**j - 1)] for j in range(1, s + 1)]
                    assert -ghost(b) % int(q) == c
                    assert (-1) ** (3 + len(row["order"])) * row["counts"][q] % int(
                        q
                    ) == c
                star = tuple(row["star"])
                v = row["orbit"][0]
                choices = stars(n, edges, v)
                assert (star, [tuple(e) for e in row["edges"]]) in choices
                tree, forest = star_masks(n, v, star, row["edges"])
                sforest = set(forest)
                mask = (1 << len(row["edges"])) - 1
                assert row["d3_diagonal"] == sum(mask ^ x in sforest for x in tree)
                assert row["d3_diagonal"] % 2 == row["c2"]["2"]
            elif row["method"] == "rooted-double-triangle":
                from .families import step
                import networkx as nx

                v = row["orbit"][0]
                G = nx.Graph()
                G.add_edges_from(edges)
                for move in row["moves"]:
                    assert move["removed"] != v
                    G, verified = step(G, move["removed"], move["b"])
                    assert move == verified
                target = next(x for x in graphs if x["id"] == row["target"])
                mapping = {int(i): j for i, j in row["mapping"].items()}
                assert (
                    set(mapping) == set(G) and len(set(mapping.values())) == target["n"]
                )
                assert {
                    tuple(sorted((mapping[a], mapping[b]))) for a, b in G.edges
                } == set(map(tuple, target["edges"]))
                assert (
                    mapping[v] == row["target_v"] and mapping[v] in row["target_orbit"]
                )
                target_rows = next(x["rows"] for x in table if x["id"] == row["target"])
                assert row["c2"] == next(
                    x["c2"] for x in target_rows if x["orbit"] == row["target_orbit"]
                )
                assert (
                    row["raw_count_F2"] % 4 == 0
                    and row["raw_count_F2"] // 4 % 2
                    == row["d3_diagonal"] % 2
                    == row["c2"]["2"]
                )
            else:
                for q, count in row["counts"].items():
                    assert (
                        count % int(q) ** 2 == 0
                        and count // int(q) ** 2 % int(q) == row["c2"][q]
                    )
            assert row["c2"]["4"] == -((t["M1"] // 2) ** 2) % 4
    assert not diag


def replay(job):
    g, r = job
    n, v, edges = g["n"], r["orbit"][0], g["edges"]
    if r["method"] == "rooted-double-triangle":
        from .census import compute

        assert compute((g, r["orbit"])) == r
        return
    qs = list(map(int, r["counts"]))
    if r["method"] in ("raw", "disconnected"):
        vs, es = decompletion(n, edges, v)
        f = symanzik(vs, es)
        assert (
            point_counts(len(es), terms_on(f, list(range(len(es)))), qs) == r["counts"]
        )
        return
    star = tuple(r["star"])
    hedges = dict(stars(n, edges, v))[star]
    assert [list(e) for e in hedges] == r["edges"]
    tree, forest = star_masks(n, v, star, hedges)
    k = len(hedges)
    order, active, f = reduce_pair(mask_poly(tree, k), mask_poly(forest, k), r["order"])
    assert (order, active, terms_on(f, active)) == (r["order"], r["active"], r["terms"])
    assert point_counts(len(active), r["terms"], qs) == r["counts"]


def replay_all(workers):
    table = read_json("census.json")
    graphs = {g["id"]: g for g in read_json("graphs.json")["graphs"]}
    jobs = [(graphs[t["id"]], r) for t in table for r in t["rows"]]
    jobs.extend((g, r) for g in read_json("ten-vertex-cuts.json") for r in g["rows"])
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for _ in pool.map(replay, jobs, chunksize=1):
            pass
    supplemental = read_json("high-loop-direct.json")
    for item in supplemental:
        replay((graphs[item["id"]], item["witness"]))
    return len(jobs) + len(supplemental)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seal", action="store_true")
    parser.add_argument("--replay", action="store_true")
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    check_table()
    if args.replay:
        print(f"{replay_all(args.workers)} certificate rows replayed")
    if args.seal:
        write_json(CERT / "manifest.json", manifest())
    assert manifest() == read_json("manifest.json")
