from collections import Counter
from hashlib import sha256
from math import factorial

import networkx as nx

from src.audit import check_table, manifest, replay
from src.census import ROOT, graph_of, read_json
from src.graphs import (
    decompletion,
    orbit_partition,
    primitive,
    simple_regular,
    small_multigraphs,
    symanzik,
)
from src.martin import martin, martin_diagonal
from src.pointcount import point_counts
from src.reduction import terms_on
from src.relations import scaled
from src.verification import published


def test_sha256_and_all_graph_certificates():
    assert manifest() == read_json("manifest.json")
    martin_ref = ROOT / "references/2304.05299_src/anc/Martin4.txt"
    if martin_ref.exists():
        assert sha256(martin_ref.read_bytes()).hexdigest() == (
            "6dd3580ff5253c785b688ea0e2df296a6fdab0849224c0294455813e87977023"
        )
    check_table()


def test_census_completeness():
    graphs = read_json("graphs.json")["graphs"]
    table = read_json("census.json")
    for n, total in [(6, 1), (7, 2), (8, 6), (9, 16), (10, 60)]:
        generated = simple_regular(n)
        assert len(generated) == total
        desired = [e for e in generated if n != 10 or primitive(n, e)]
        stored = [g for g in graphs if g["n"] == n and not g["id"].startswith("multi")]
        assert len(desired) == len(stored)
        actual = [graph_of(g["edges"]) for g in stored]
        for edges in desired:
            G = graph_of(edges)
            assert sum(nx.is_isomorphic(G, H) for H in actual) == 1
    eight = [g for g in table if g["id"].startswith("P8,")]
    assert {g["id"] for g in eight} == {f"P8,{k}" for k in range(1, 42)}
    assert sum(len(g["rows"]) for g in eight) == 203
    assert Counter(g["rows"][0]["c2"]["4"] for g in eight) == {3: 18, 0: 23}
    extra = [g for g in graphs if g["id"].startswith("S10,")]
    assert len(extra) == 8 and all(
        nx.node_connectivity(graph_of(g["edges"])) == 3 for g in extra
    )


def test_all_small_multigraphs_and_original_counts():
    boundary = read_json("boundary.json")
    for n, count, orbits in [(4, 15, 17), (5, 49, 78)]:
        gs = small_multigraphs(n, allow_loops=True)
        valid = [g for g in gs if any((i, i) not in g for i in range(n))]
        actual = [g for g in boundary if g["n"] == n]
        assert (
            len(actual) == len(valid) == count
            and sum(len(g["rows"]) for g in actual) == orbits
        )
        for g, gen in zip(actual, valid):
            edges = list(map(tuple, g["edges"]))
            assert edges == gen
            assert martin(n, edges) == g["M1"]
            assert [r["orbit"] for r in g["rows"]] == [
                o for o in orbit_partition(n, edges) if (o[0], o[0]) not in edges
            ]
            for r in g["rows"]:
                vs, es = decompletion(n, edges, r["orbit"][0])
                f = symanzik(vs, es)
                assert (
                    point_counts(
                        len(es),
                        terms_on(f, list(range(len(es)))),
                        map(int, r["counts"]),
                    )
                    == r["counts"]
                )
                assert r["c2"] == {
                    q: (v // int(q) ** 2) % int(q) for q, v in r["counts"].items()
                }
                if n == 5:
                    from src.dodgson import fifth

                    coeff = r["D5_coefficient"]
                    if f:
                        assert fifth(vs, es, range(5)) == f.context().gen(5) * coeff
                    else:
                        assert coeff is None
                    assert coeff in (None, 0, -1)
                    assert (coeff == -1) == (g["M1"] % 4 == 2)
                    assert all(
                        c == (-int(coeff == -1)) % int(q) for q, c in r["c2"].items()
                    )
                    assert g["M1"] % 2 == 0
                    assert r["c2"]["4"] == -((g["M1"] // 2) ** 2) % 4
    five = [r["c2"]["4"] for g in boundary if g["n"] == 5 for r in g["rows"]]
    assert Counter(five) == {0: 77, 3: 1}
    assert Counter(
        r["D5_coefficient"] for g in boundary if g["n"] == 5 for r in g["rows"]
    ) == {None: 41, 0: 36, -1: 1}


def test_all_ancillary_martin_values_and_computed_samples():
    martin_ref = ROOT / "references/2304.05299_src/anc/Martin4.txt"
    published_data = published() if martin_ref.exists() else None
    graphs = {g["id"]: g for g in read_json("graphs.json")["graphs"]}
    for row in read_json("martin.json"):
        name = row["id"]
        g = graphs[name]
        n, edges = g["n"], g["edges"]
        loops, k = map(int, name[1:].split(","))
        if published_data is not None:
            assert row["source_M"] == {
                str(r): v
                for (ell, i, r), v in published_data.items()
                if (ell, i) == (loops, k)
            }
        assert row["transition_r"] == list(range(1, len(row["source_M"]) + 1))
        # Every value is checked against the primary table when present. Full recursion
        # replay is a separate entry point; exercise small and duplicated graphs here.
        for r in [r for r in row["transition_r"] if r <= 3 or loops <= 4]:
            assert martin(n, edges, r) == row["source_M"][str(r)]
        for r in row["tree_diagonal_r"]:
            assert martin_diagonal(n, edges, r) == row["source_M"][str(r)]
        for r, d in row["full_diagonals"].items():
            assert d * factorial(int(r)) ** (2 * loops) == row["source_M"][
                r
            ] * factorial(2 * int(r))


def test_cut_twist_and_double_triangle_witnesses():
    graphs = {g["id"]: graph_of(g["edges"]) for g in read_json("graphs.json")["graphs"]}
    ts = {g["id"]: g for g in read_json("census.json")}
    relations = read_json("relations.json")
    assert Counter(r["kind"] for r in relations["pairs"]) == {
        "twist": 9,
        "double-triangle": 30,
    }
    for w in relations["pairs"]:
        G = graphs[w["source"]].copy()
        H = graphs[w["target"]]
        if w["kind"] == "twist":
            S = w["cut"]
            perm = dict(zip(S, w["perm"]))
            assert len(set(S)) == 4 and all(
                perm[v] != v and perm[perm[v]] == v for v in S
            )
            left = set(tuple(sorted(e)) for e in w["left"])
            all_edges = set(tuple(sorted(e)) for e in G.edges)
            assert left <= all_edges
            assert {v for e in left for v in e} & {
                v for e in all_edges - left for v in e
            } == set(S)
            assert all(
                sum(v in e for e in left) == sum(perm[v] in e for e in left) for v in S
            )
            G.remove_edges_from(left)
            G.add_edges_from((perm.get(a, a), perm.get(b, b)) for a, b in left)
        else:
            a, b, c, d, e = [w[k] for k in ("removed", "b", "c", "d", "e")]
            assert set(G[a]) == {b, c, d, e} and set(G[a]) & set(G[b]) == {c, d}
            assert not G.has_edge(c, d) and not G.has_edge(b, e)
            G.remove_node(a)
            G.add_edges_from([(c, d), (b, e)])
        mapping = dict(zip(sorted(G), w["mapping"], strict=True))
        assert {tuple(sorted((mapping[a], mapping[b]))) for a, b in G.edges} == {
            tuple(sorted(e)) for e in H.edges
        }
        for q in ("4", "8", "9", "16"):
            assert (
                len(
                    {
                        r["c2"][q]
                        for key in ("source", "target")
                        for r in ts[w[key]]["rows"]
                    }
                )
                == 1
            )
    for row in relations["cuts"]:
        G = graphs[row["id"]]
        S = row["vertices"]
        if row["kind"] == "vertex-cut":
            assert len(S) == 3 and not nx.is_connected(G.subgraph(set(G) - set(S)))
        else:
            assert 1 < len(S) < len(G) - 1 and len(list(nx.edge_boundary(G, S))) == 4
        assert all(not any(r["c2"].values()) for r in ts[row["id"]]["rows"])


def test_candidate_obstruction_and_two_unexplained_pairs():
    from fractions import Fraction
    from src.diagonals import ghost

    H = read_json("hypotheses.json")
    by_id = {g["id"]: g for g in read_json("census.json")}
    refs = {g["id"]: g["full_diagonals"] for g in read_json("martin.json")}
    for row in H["rows"]:
        for q, data in row["scaled"].items():
            p, s = {"4": (2, 2), "8": (2, 3), "9": (3, 2)}[q]
            b = [
                Fraction(refs[row["id"]][str(p**j - 1)], 3 * p ** (2 * j))
                for j in range(1, s + 1)
            ]
            a = -ghost(b)
            assert data["prediction"] == a.numerator * pow(
                a.denominator, -1, int(q)
            ) % int(q)
            assert (
                data["prediction"]
                == data["observed"]
                == by_id[row["id"]]["rows"][0]["c2"][q]
            )
    w = H["counterexample"]
    g = next(g for g in read_json("graphs.json")["graphs"] if g["id"] == w["id"])
    b, z = scaled(g["n"], g["edges"], w["p"], w["s"])
    assert b == w["scaled_diagonals"] and z == w["prediction"] == 9
    assert by_id[w["id"]]["rows"][0]["c2"]["25"] == w["observed"] == 24
    for a, b in [("P8,30", "P8,36"), ("P8,31", "P8,35")]:
        for q in ("4", "8", "9", "16"):
            assert by_id[a]["rows"][0]["c2"][q] == by_id[b]["rows"][0]["c2"][q]


def test_raw_small_graphs_and_brown_replays():
    graphs = {g["id"]: g for g in read_json("graphs.json")["graphs"]}
    ts = {g["id"]: g for g in read_json("census.json")}
    for r in read_json("raw.json"):
        g = graphs[r["id"]]
        vs, es = decompletion(g["n"], g["edges"], r["v"])
        f = symanzik(vs, es)
        assert (
            point_counts(
                len(es), terms_on(f, list(range(len(es)))), list(map(int, r["counts"]))
            )
            == r["counts"]
        )
        target = next(a for a in ts[r["id"]]["rows"] if r["v"] in a["orbit"])
        assert all(
            c % int(q) ** 2 == 0 and c // int(q) ** 2 % int(q) == target["c2"][q]
            for q, c in r["counts"].items()
        )
    for name in ["P4,1", "P7,11", "P8,30", "P8,36", "P8,37", "multi6-cut"]:
        replay((graphs[name], ts[name]["rows"][0]))


def test_literal_unreduced_sixth_powers():
    from src.graphs import mask_poly, star_masks
    from src.lifts import six_power_projection
    from src.diagonals import central

    ts = {g["id"]: g for g in read_json("census.json")}
    checks = read_json("star-projections.json")
    for w in checks:
        g = ts[w["id"]]
        r = next(r for r in g["rows"] if r["orbit"][0] == w["v"])
        n = w["N"]
        tree, forest = star_masks((n + 7) // 2, w["v"], r["star"], r["edges"])
        F = mask_poly(tree, n) * mask_poly(forest, n)
        terms = terms_on(F, list(range(n)))
        assert w["b1"] == central(n, terms, 1)
        assert w["middle6"] == central(n, terms, 6)
        assert (
            w["positive_multiple_sum_mod4"]
            == six_power_projection(n, terms)
            == (-r["c2"]["4"]) % 4
        )
        assert (
            w["off_diagonal_mod4"]
            == (w["positive_multiple_sum_mod4"] - w["middle6"]) % 4
        )
    r = next(w for w in checks if w["id"] == "P5,1")
    assert (r["middle6"], r["positive_multiple_sum_mod4"], r["off_diagonal_mod4"]) == (
        104959,
        1,
        2,
    )


def test_named_prime_and_extension_obstructions():
    tables = {g["id"]: g for g in read_json("census.json")}

    def c(name, q):
        return tables[name]["rows"][0]["c2"][str(q)]

    assert tables["P8,16"]["M1"] == tables["P8,29"]["M1"] == 584
    assert (c("P8,16", 9), c("P8,29", 9)) == (0, 8)
    assert tables["P8,24"]["M1"] == tables["P8,38"]["M1"] == 656
    assert (c("P8,24", 9), c("P8,38", 9)) == (8, 5)
    assert c("P8,39", 3) == c("P3,1", 3) == 2
    assert (c("P8,39", 9), c("P3,1", 9)) == (5, 8)
    assert c("P8,36", 2) == c("P8,37", 2) == 1
    assert (c("P8,36", 8), c("P8,37", 8)) == (1, 7)


def test_all_remaining_ten_vertex_simple_graphs():
    from src.lifts import characteristic
    from src.diagonals import ghost

    table = read_json("ten-vertex-cuts.json")
    extra = [e for e in simple_regular(10) if not primitive(10, e)]
    assert len(extra) == len(table) == 11 and sum(len(g["rows"]) for g in table) == 38
    reasons = Counter()
    for edges, g in zip(extra, table, strict=True):
        assert edges == list(map(tuple, g["edges"]))
        G = graph_of(edges)
        side = set(g["side"])
        assert set(map(tuple, g["cut"])) == set(nx.edge_boundary(G, side))
        assert len(g["cut"]) in (0, 4) and 1 < len(side) < 9
        assert [r["orbit"] for r in g["rows"]] == orbit_partition(10, edges)
        for r in g["rows"]:
            v = r["orbit"][0]
            V, E = decompletion(10, edges, v)
            if r["method"] == "disconnected":
                assert len(g["cut"]) == 0
                assert not symanzik(V, E)
                reasons["disconnected"] += 1
            else:
                assert set(r["free"]) == {
                    i
                    for i in range(len(r["active"]))
                    if all(e[i] == 0 for _, e in r["terms"])
                }
                assert r["free"]
                reasons["missing" if r["terms"] else "zero"] += 1
                tree = symanzik(V, E)
                assert (
                    r["raw_F2"]
                    == point_counts(len(E), terms_on(tree, list(range(len(E)))), [2])[
                        "2"
                    ]
                )
                assert r["raw_F2"] % 8 == 0
                for q, c2 in r["c2"].items():
                    p, s = characteristic(int(q))
                    assert c2 == (-ghost([0] * s)) % int(q) == 0
            replay((g, r))
    assert reasons == {"disconnected": 1, "zero": 33, "missing": 4}
