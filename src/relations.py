"""Explicit graph operations, a scaled Martin-diagonal test and a higher-field obstruction."""

from fractions import Fraction
from itertools import combinations, product
from math import factorial

import networkx as nx

from .census import CERT, graph_of, read_json, write_json
from .diagonals import ghost
from .martin import martin


def iso_map(g, h):
    m = nx.algorithms.isomorphism.GraphMatcher(g, h)
    if m.is_isomorphic():
        return [m.mapping[i] for i in sorted(g)]


def twists(g):
    for cut in combinations(g, 4):
        components = list(nx.connected_components(g.subgraph(set(g) - set(cut))))
        if len(components) != 2 or min(map(len, components)) < 2:
            continue
        inside = components[0]
        internal = list(g.subgraph(cut).edges)
        touching = [(a, b) for a, b in g.edges if a in inside or b in inside]
        for flags in product([False, True], repeat=len(internal)):
            left = touching + [e for e, f in zip(internal, flags) if f]
            for j in range(1, 4):
                rest = [x for x in cut if x not in (cut[0], cut[j])]
                perm = {
                    cut[0]: cut[j],
                    cut[j]: cut[0],
                    rest[0]: rest[1],
                    rest[1]: rest[0],
                }
                h = g.copy()
                h.remove_edges_from(left)
                h.add_edges_from((perm.get(a, a), perm.get(b, b)) for a, b in left)
                if all(d == 4 for _, d in h.degree):
                    yield h, dict(cut=list(cut), left=left, perm=[perm[v] for v in cut])


def make_relations():
    graphs = {
        g["id"]: graph_of(g["edges"])
        for g in read_json("graphs.json")["graphs"]
        if g["id"].startswith("P")
    }
    tables = {g["id"]: g for g in read_json("census.json")}
    pairs = []
    for name, g in graphs.items():
        if not name.startswith("P8,"):
            continue
        k = int(name.split(",")[1])
        candidates = {
            h: H
            for h, H in graphs.items()
            if h.startswith("P8,")
            and int(h.split(",")[1]) > k
            and tables[h]["M1"] == tables[name]["M1"]
        }
        if not candidates:
            continue
        for h, spec in twists(g):
            for t in list(candidates):
                m = iso_map(h, candidates[t])
                if m:
                    pairs.append(
                        dict(kind="twist", source=name, target=t, mapping=m, **spec)
                    )
                    del candidates[t]
            if not candidates:
                break
    for name, g in graphs.items():
        if not name.startswith("P8,"):
            continue
        found = False
        for a, b in g.edges:
            common = sorted(set(g[a]) & set(g[b]))
            if len(common) != 2 or g.has_edge(*common):
                continue
            c, d = common
            extra = set(g[a]) - {b, c, d}
            e = extra.pop()
            if g.has_edge(b, e):
                continue
            h = g.copy()
            h.remove_node(a)
            h.add_edges_from([(b, e), (c, d)])
            for t, H in graphs.items():
                if not t.startswith("P7,"):
                    continue
                m = iso_map(h, H)
                if m:
                    pairs.append(
                        dict(
                            kind="double-triangle",
                            source=name,
                            target=t,
                            removed=a,
                            b=b,
                            c=c,
                            d=d,
                            e=e,
                            mapping=m,
                        )
                    )
                    found = True
                    break
            if found:
                break
    for pair in pairs:
        for q in ("2", "3", "4", "8", "9", "16"):
            values = {
                r["c2"][q]
                for side in ("source", "target")
                for r in tables[pair[side]]["rows"]
            }
            assert len(values) == 1
    cuts = []
    for k in (3, 4):
        for g in read_json("graphs.json")["graphs"]:
            if g["id"] == "multi6-cut":
                continue
            G = graph_of(g["edges"])
            if k == 3:
                split = next(
                    (
                        list(S)
                        for S in combinations(G, 3)
                        if not nx.is_connected(G.subgraph(set(G) - set(S)))
                    ),
                    None,
                )
            else:
                split = next(
                    (
                        list(S)
                        for size in range(2, len(G) // 2 + 1)
                        for S in combinations(G, size)
                        if len(list(nx.edge_boundary(G, S))) == 4
                    ),
                    None,
                )
            if split:
                assert all(
                    all(c == 0 for c in r["c2"].values())
                    for r in tables[g["id"]]["rows"]
                )
                cuts.append(
                    dict(
                        kind="vertex-cut" if k == 3 else "edge-cut-side",
                        id=g["id"],
                        vertices=split,
                    )
                )
                break
    write_json(CERT / "relations.json", dict(pairs=pairs, cuts=cuts))


def scaled(n, edges, p, s):
    b = []
    for j in range(1, s + 1):
        r = p**j - 1
        d = factorial(2 * r) * martin(n, edges, r) // factorial(r) ** (2 * n - 4)
        b.append(Fraction(d, 3 * p ** (2 * j)))
    a = -ghost(b)
    return [str(v) for v in b], a.numerator * pow(a.denominator, -1, p**s) % p**s


def make_hypotheses():
    tables = {g["id"]: g for g in read_json("census.json")}
    out = []
    for g in read_json("martin.json"):
        name = g["id"]
        d = g["full_diagonals"]
        result = {}
        for p, s in [(2, 2), (2, 3), (3, 2)]:
            if str(p**s - 1) not in d:
                continue
            b = [Fraction(d[str(p**j - 1)], 3 * p ** (2 * j)) for j in range(1, s + 1)]
            a = -ghost(b)
            prediction = a.numerator * pow(a.denominator, -1, p**s) % p**s
            observed = tables[name]["rows"][0]["c2"][str(p**s)]
            result[str(p**s)] = dict(prediction=prediction, observed=observed)
        out.append(dict(id=name, scaled=result))
    graph = next(g for g in read_json("graphs.json")["graphs"] if g["id"] == "P4,1")
    b, z = scaled(graph["n"], graph["edges"], 5, 2)
    observed = tables["P4,1"]["rows"][0]["c2"]["25"]
    assert z != observed
    write_json(
        CERT / "hypotheses.json",
        dict(
            rows=out,
            counterexample=dict(
                id="P4,1", p=5, s=2, scaled_diagonals=b, prediction=z, observed=observed
            ),
        ),
    )


if __name__ == "__main__":
    make_relations()
    make_hypotheses()
