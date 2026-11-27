"""Root-preserving double-triangle witnesses (Hu–Schnetz–Shaw–Yeats, Theorem 3.5)."""

from itertools import permutations

import networkx as nx

from .graphs import decompletion, orbit_partition, star_masks, stars, symanzik
from .pointcount import point_counts
from .reduction import terms_on


def step(graph, a, b):
    shared = sorted(set(graph[a]) & set(graph[b]))
    if not graph.has_edge(a, b) or len(shared) != 2 or graph.has_edge(*shared):
        return None
    c, d = shared
    extras = set(graph[a]) - {b, c, d}
    if len(extras) != 1:
        return None
    e = extras.pop()
    if graph.has_edge(b, e):
        return None
    h = graph.copy()
    h.remove_node(a)
    h.add_edges_from([(b, e), (c, d)])
    return h, dict(removed=a, b=b, c=c, d=d, e=e)


def chain(source, root, target):
    """Find a chain to the labelled target, never removing the distinguished vertex."""
    if len(source) == len(target):
        match = nx.algorithms.isomorphism.GraphMatcher(source, target)
        if match.is_isomorphic():
            return [], {str(i): match.mapping[i] for i in sorted(source)}
        return None
    for a, b in sorted((i, j) for edge in source.edges for i, j in permutations(edge)):
        if a == root:
            continue
        reduced = step(source, a, b)
        if reduced is None:
            continue
        h, description = reduced
        rest = chain(h, root, target)
        if rest is not None:
            moves, mapping = rest
            return [description] + moves, mapping
    return None


def double_triangle_row(graph, orbit, target, target_row):
    """Keep the original raw binary count and its independent forest coefficient."""
    v = orbit[0]
    G = nx.Graph()
    G.add_edges_from(graph["edges"])
    H = nx.Graph()
    H.add_edges_from(target["edges"])
    moves, mapping = chain(G, v, H)
    last = mapping[str(v)]
    orbit_at_target = next(
        o for o in orbit_partition(target["n"], target["edges"]) if last in o
    )
    reduced = target_row(orbit_at_target)
    vs, es = decompletion(graph["n"], graph["edges"], v)
    f = symanzik(vs, es)
    count = point_counts(len(es), terms_on(f, list(range(len(es)))), [2])["2"]
    star, he = stars(graph["n"], graph["edges"], v)[0]
    tree, forest = star_masks(graph["n"], v, star, he)
    fs = set(forest)
    full = (1 << len(he)) - 1
    bitcount = sum(full ^ t in fs for t in tree)
    assert count % 4 == 0 and count // 4 % 2 == bitcount % 2 == reduced["c2"]["2"]
    assert -(bitcount**2) % 4 == reduced["c2"]["4"]
    return dict(
        method="rooted-double-triangle",
        orbit=orbit,
        moves=moves,
        mapping=mapping,
        target=target["id"],
        target_v=last,
        target_orbit=orbit_at_target,
        star=list(star),
        d3_diagonal=bitcount,
        raw_count_F2=count,
        c2=reduced["c2"],
    )
