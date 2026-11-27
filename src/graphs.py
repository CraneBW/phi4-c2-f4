"""Labelled edges, complementary forest monomials, and small regular graph censuses."""

from collections import Counter
from itertools import combinations, product

import networkx as nx
from flint import fmpz_mpoly_ctx


def forest_masks(vertices, edges, parts):
    """Each bit marks an edge outside the forest. Parallel edges stay distinct."""
    vertices = tuple(sorted(vertices))
    pos = {v: i for i, v in enumerate(vertices)}
    groups = [[pos[v] for v in part] for part in parts]
    ends = [(pos[a], pos[b]) for a, b in edges]
    size = len(vertices) - len(parts)
    if size < 0 or any(not part for part in parts):
        return []
    full = (1 << len(edges)) - 1
    masks = []
    for subset in combinations(range(len(edges)), size):
        parent = list(range(len(vertices)))

        def root(k):
            while parent[k] != k:
                k = parent[k]
            return k

        mask = full
        for i in subset:
            a, b = ends[i]
            a, b = root(a), root(b)
            if a == b:
                break
            parent[a] = b
            mask ^= 1 << i
        else:
            heads = [root(part[0]) for part in groups]
            if len(set(heads)) == len(groups) and all(
                root(v) == head for head, part in zip(heads, groups) for v in part
            ):
                masks.append(mask)
    return masks


def context(n):
    return fmpz_mpoly_ctx.get(tuple(f"x{i}" for i in range(n)))


def mask_poly(masks, n):
    return context(n).from_dict({tuple(m >> i & 1 for i in range(n)): 1 for m in masks})


def symanzik(vertices, edges):
    return mask_poly(forest_masks(vertices, edges, [[min(vertices)]]), len(edges))


def kirchhoff(vertices, edges):
    """Spanning-tree monomials on the edges in the tree, dual to Symanzik."""
    full = (1 << len(edges)) - 1
    complements = forest_masks(vertices, edges, [[min(vertices)]])
    return mask_poly((full ^ mask for mask in complements), len(edges))


def decompletion(n, edges, v):
    return set(range(n)) - {v}, [tuple(e) for e in edges if v not in e]


def stars(n, edges, v):
    """Try stars with a short cycle first. A separated edge divides the forest polynomial."""
    verts, gedges = decompletion(n, edges, v)
    choices = []
    for w in sorted(verts):
        adjacent = [b if a == w else a for a, b in gedges if w in (a, b)]
        if len(adjacent) != 3 or w in adjacent:
            continue
        hedges = [e for e in gedges if w not in e]
        for i, c in enumerate(adjacent):
            a, b = adjacent[i - 2], adjacent[i - 1]
            cut = sum(c in e and (a in e or b in e) for e in hedges)
            choices.append(((-cut, w, i), (w, a, b, c), hedges))
    return [(s, e) for _, s, e in sorted(choices)]


def star_masks(n, v, star, hedges):
    w, a, b, c = star
    hverts = set(range(n)) - {v, w}
    tree = forest_masks(hverts, hedges, [[min(hverts)]])
    forest = forest_masks(hverts, hedges, [[a, b], [c]])
    return tree, forest


def orbit_partition(n, edges):
    """Uniqueness of regular completion identifies deletion isomorphisms with orbits."""
    graph = nx.MultiGraph()
    graph.add_nodes_from(range(n))
    graph.add_edges_from(edges)
    orbits = []
    for v in range(n):
        g = graph.copy()
        g.remove_node(v)
        for h, orbit in orbits:
            if nx.is_isomorphic(g, h):
                orbit.append(v)
                break
        else:
            orbits.append((g, [v]))
    return [o for _, o in orbits]


def simple_regular(n, degree=4):
    """Fill adjacency rows. Later vertices with equal prefixes are interchangeable."""
    seen = {}

    def complete(i, groups, edges):
        if i == n:
            graph = nx.Graph()
            graph.add_nodes_from(range(n))
            graph.add_edges_from(edges)
            # Neighbourhood triangle counts are isomorphism invariants.
            signature = tuple(sorted(nx.triangles(graph).values()))
            bucket = seen.setdefault(signature, [])
            if not any(nx.is_isomorphic(graph, h) for h in bucket):
                bucket.append(graph)
                yield list(edges)
            return
        remaining = degree - sum(b == i for _, b in edges)
        if not 0 <= remaining <= n - i - 1:
            return
        groups = [[v for v in cell if v != i] for cell in groups]
        groups = [cell for cell in groups if cell]
        for counts in product(
            *(range(min(len(cell), remaining) + 1) for cell in groups)
        ):
            if sum(counts) != remaining:
                continue
            children, added = [], []
            for cell, k in zip(groups, counts):
                children.extend(c for c in (cell[:k], cell[k:]) if c)
                added.extend((i, v) for v in cell[:k])
            yield from complete(i + 1, children, edges + added)

    return list(complete(0, [list(range(n))], []))


def small_multigraphs(n, allow_loops=False):
    """All 4-regular multigraphs on n vertices up to isomorphism (boundary census)."""
    seen = {}

    def fill(i, degree, edges):
        if i == n:
            graph = nx.MultiGraph()
            graph.add_nodes_from(range(n))
            graph.add_edges_from(edges)
            key = tuple(sorted(Counter(edges).values()))
            bucket = seen.setdefault(key, [])
            if not any(nx.is_isomorphic(graph, h) for h in bucket):
                bucket.append(graph)
                yield edges
            return
        for loops in range(degree[i] // 2 + 1 if allow_loops else 1):
            target = degree[i] - 2 * loops
            for amounts in product(
                *(range(min(d, target) + 1) for d in degree[i + 1 :])
            ):
                if sum(amounts) == target:
                    ds = degree.copy()
                    extra = [(i, i)] * loops
                    for j, k in enumerate(amounts, i + 1):
                        ds[j] -= k
                        extra.extend([(i, j)] * k)
                    yield from fill(i + 1, ds, edges + extra)

    return list(fill(0, [4] * n, []))


def primitive(n, edges):
    """For a loopless connected quartic graph, every nontrivial cut has size >= 6."""
    for k in range(1, n // 2 + 1):
        for part in combinations(range(n), k):
            side = set(part)
            cut = sum((a in side) != (b in side) for a, b in edges)
            if cut < (4 if k == 1 else 6):
                return False
    return True
