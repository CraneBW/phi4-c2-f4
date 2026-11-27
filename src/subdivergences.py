"""Fifth-denominator witnesses for parallel edges and cuts of size at most two."""

from itertools import combinations

import networkx as nx

from .census import CERT, FIELDS, write_json
from .dodgson import fifth
from .graphs import (
    decompletion,
    orbit_partition,
    primitive,
    simple_regular,
    stars,
    symanzik,
)
from .pointcount import point_counts
from .reduction import denominator, terms_on


def doubled_cycle(start, size):
    return [
        tuple(sorted((start + i, start + (i + 1) % size)))
        for i in range(size)
        for _ in range(2)
    ]


def one_double(n):
    simple = {tuple(sorted((i, (i + step) % n))) for i in range(n) for step in (1, 2)}
    for a, b in sorted(simple):
        for c, d in ((i, j) for i in range(n) for j in range(n) if i != j):
            if len({a, b, c, d}) != 4:
                continue
            ac, bd, cd = (tuple(sorted(e)) for e in ((a, c), (b, d), (c, d)))
            if ac in simple and bd in simple and cd not in simple:
                return sorted(simple - {ac, bd} | {cd}) + [(a, b)]
    raise ValueError("no switch creating exactly one doubled edge")


def samples():
    for n in range(6, 10):
        yield n, "doubled-cycle", doubled_cycle(0, n)
        yield n, "one-double", one_double(n)
        left, right = doubled_cycle(0, 3), doubled_cycle(3, n - 3)
        left.remove((0, 1))
        right.remove((3, 4))
        yield n, "two-edge-join", left + right + [(0, 3), (1, 4)]


def vanishing_order(vertices, edges):
    """Choose a,b admitting no spanning tree containing both, or none omitting both."""
    for a, b in combinations(range(len(edges)), 2):
        if (
            edges[a] == edges[b]
            or edges[a][0] == edges[a][1]
            or edges[b][0] == edges[b][1]
        ):
            return "cycle", [a, b] + [j for j in range(len(edges)) if j not in (a, b)][
                :3
            ]
    for a, b in combinations(range(len(edges)), 2):
        g = nx.Graph()
        g.add_nodes_from(vertices)
        g.add_edges_from(e for i, e in enumerate(edges) if i not in (a, b))
        if not nx.is_connected(g):
            return "cut", [a, b] + [j for j in range(len(edges)) if j not in (a, b)][:3]
    raise ValueError("no pair certified by the parallel-edge or cut criterion")


def certificate():
    result = []
    for n, name, edges in samples():
        rows = []
        for orbit in orbit_partition(n, edges):
            vs, es = decompletion(n, edges, orbit[0])
            kind, order = vanishing_order(vs, es)
            assert not fifth(vs, es, order)
            tree = symanzik(vs, es)
            qs = [2, 3, 4, 8, 9] if n == 6 else ([2, 4] if n == 7 else [2])
            counts = point_counts(len(es), terms_on(tree, list(range(len(es)))), qs)
            assert all(c % int(q) ** 3 == 0 for q, c in counts.items())
            if name == "doubled-cycle":
                assert all(
                    c == int(q) ** len(es) - (int(q) ** 2 - int(q)) ** (n - 2)
                    for q, c in counts.items()
                )
            rows.append(dict(orbit=orbit, reason=kind, order=order, raw=counts))
        result.append(dict(family=name, n=n, edges=[list(e) for e in edges], rows=rows))
    return result


def ten_vertex_cuts():
    """All ten-vertex simple quartics outside the cyclic six-edge-connectivity list."""

    result = []
    n = 10
    all_vertices = set(range(n))
    for edges in simple_regular(n):
        if primitive(n, edges):
            continue
        name = f"C10,{len(result) + 1}"
        g = nx.Graph(edges)
        part = next(
            part
            for k in range(2, n // 2 + 1)
            for part in combinations(range(n), k)
            if len(list(nx.edge_boundary(g, part))) <= 4
            and nx.is_connected(g.subgraph(part))
            and nx.is_connected(g.subgraph(all_vertices - set(part)))
        )
        crossing = list(nx.edge_boundary(g, part))
        graph = dict(id=name, n=n, edges=[list(e) for e in edges])
        rows = []
        for orbit in orbit_partition(n, edges):
            v = orbit[0]
            h = g.copy()
            h.remove_node(v)
            if not nx.is_connected(h):
                rows.append(
                    dict(
                        orbit=orbit,
                        method="disconnected",
                        counts={str(q): q**16 for q in FIELDS + [25]},
                        c2={str(q): 0 for q in FIELDS + [25]},
                    )
                )
                continue
            # A zero denominator gives its entire affine point count immediately.
            # A free affine coordinate proves zero residue over every field.
            choices = []
            for i in range(len(stars(n, edges, v))):
                den = denominator(n, edges, v, i)
                size = len(den["active"])
                unused = [
                    k for k in range(size) if all(e[k] == 0 for _, e in den["terms"])
                ]
                if unused:
                    choices.append((len(den["terms"]), i, unused, den))
                if not den["terms"]:
                    break
            _, _, unused, den = min(choices, key=lambda t: t[:2])
            size = len(den["active"])
            qs = FIELDS + [25] if not den["terms"] else [2, 3]
            exact = point_counts(size, den["terms"], qs)
            assert all(c % int(q) == 0 for q, c in exact.items())
            vs, es = decompletion(n, edges, v)
            tree = symanzik(vs, es)
            raw = point_counts(len(es), terms_on(tree, list(range(len(es)))), [2])["2"]
            assert raw % 8 == 0
            rows.append(
                dict(
                    orbit=orbit,
                    method="brown",
                    **den,
                    free=unused,
                    raw_F2=raw,
                    counts=exact,
                    c2={str(q): 0 for q in FIELDS + [25]},
                )
            )
        graph.update(side=list(part), cut=[list(e) for e in crossing], rows=rows)
        result.append(graph)
    return result


if __name__ == "__main__":
    write_json(CERT / "multigraphs.json", certificate())
    write_json(CERT / "ten-vertex-cuts.json", ten_vertex_cuts())
