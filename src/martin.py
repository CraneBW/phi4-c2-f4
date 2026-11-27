"""Exact transition multiplicities and an independent diagonal via labelled tree choices."""

from collections import Counter
from functools import cache
from itertools import combinations
from math import comb, factorial, prod

from .graphs import decompletion, forest_masks


@cache
def pairings(degrees):
    """All loop-free pairing tables of half-edges, with their labelled multiplicities."""
    if not any(degrees):
        return (((), 1),)
    i = next(j for j, d in enumerate(degrees) if d)
    result = []

    def fill(j, remaining, counts):
        if j == len(degrees):
            if remaining:
                return
            ds = list(degrees)
            ds[i] = 0
            for b, k in counts:
                ds[b] -= k
            # Choose partners at each other vertex, then biject them with the i-stubs.
            weight = factorial(degrees[i]) * prod(
                comb(degrees[b], k) for b, k in counts
            )
            for rows, mult in pairings(tuple(ds)):
                result.append(
                    (tuple((i, b, k) for b, k in counts) + rows, weight * mult)
                )
            return
        for k in range(min(degrees[j], remaining) + 1):
            fill(j + 1, remaining - k, counts + ([(j, k)] if k else []))

    fill(i + 1, degrees[i], [])
    return tuple(result)


def martin(n, edges, r=1):
    if r < 1 or n < 3:
        raise ValueError("positive multiplicity and at least three vertices required")
    if any(a == b for a, b in edges):
        return 0
    multiplicity = Counter(tuple(sorted(e)) for e in edges)

    facts = [factorial(i) for i in range(4 * r + 1)]

    @cache
    def expand(size, matrix):
        if size == 3:
            return 1
        # At an endpoint with more than half its stubs going to one neighbour,
        # every matching makes a loop. At four vertices the pairing table is unique.
        if max(matrix) > 2 * r:
            return 0
        if size == 4:
            incident = matrix[:3]
            return prod(facts[k] for k in incident) // prod(
                facts[2 * r - k] for k in incident
            )
        pairs = list(combinations(range(size), 2))
        adj = dict(zip(pairs, matrix))
        # Eliminate a vertex with few distinct neighbours to control branching.
        v = min(
            range(size), key=lambda i: sum(bool(k) for ab, k in adj.items() if i in ab)
        )
        others = [i for i in range(size) if i != v]
        deg = tuple(adj[tuple(sorted((v, i)))] for i in others)
        base = {
            (i, j): adj[others[i], others[j]]
            for i, j in combinations(range(size - 1), 2)
        }
        total = 0
        for rows, count in pairings(deg):
            m = base.copy()
            for a, b, k in rows:
                m[a, b] += k
            total += count * expand(size - 1, tuple(m.values()))
        return total

    value = expand(
        n, tuple(r * multiplicity[a, b] for a, b in combinations(range(n), 2))
    )
    expand.cache_clear()
    return value


def martin_diagonal(n, edges, r=1, v=0):
    verts, graph = decompletion(n, edges, v)
    m = len(graph)
    trees = forest_masks(verts, graph, [[min(verts)]])
    if r == 1:
        tree_set = set(trees)
        d = sum(((1 << m) - 1) ^ t in tree_set for t in trees)
    else:
        # Meet in the middle, using radix 2r+1 so digit sums never carry.
        radix = 2 * r + 1
        codes = [sum(radix**j for j in range(m) if t >> j & 1) for t in trees]
        half = {0: 1}
        for _ in range(r):
            counts = Counter()
            for old, weight in half.items():
                for code in codes:
                    counts[old + code] += weight
            half = counts
        target = r * sum(radix**j for j in range(m))
        d = sum(a * half.get(target - u, 0) for u, a in half.items())
    value, rem = divmod(d * factorial(r) ** m, factorial(2 * r))
    assert rem == 0
    return value
