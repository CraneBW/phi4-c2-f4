"""Generic signed Dodgson minors. Rows are edges first, followed by reduced incidence rows."""

from itertools import combinations

from flint import fmpz_mat

from .graphs import context
from .reduction import resultant


def minor(vertices, edges, rows_del, cols_del, zeroed=()):
    """Delete edge rows rows_del and columns cols_del; set variables in zeroed to zero."""
    verts = sorted(vertices)
    n, m = len(verts), len(edges)
    rows_set, cols_set, zero_set = set(rows_del), set(cols_del), set(zeroed)
    if len(rows_set) != len(cols_set) or not (rows_set | cols_set | zero_set) <= set(
        range(m)
    ):
        raise ValueError("invalid Dodgson indices")
    h = m - n + 1
    size = h - len(rows_set)
    ctx = context(m)
    if size < 0:
        return ctx.constant(0)
    canonical = set(range(m))
    chords = sorted(canonical - rows_set - cols_set - zero_set)
    incidence = [[int(v == a) - int(v == b) for a, b in edges] for v in verts[1:]]
    dets = {}

    def tree_det(removed):
        key = tuple(sorted(canonical - removed))
        if key not in dets:
            dets[key] = int(
                fmpz_mat([[row[i] for i in key] for row in incidence]).det()
            )
        return dets[key]

    terms = {}
    for chosen in combinations(chords, size):
        A = set(chosen)
        d = tree_det(rows_set | A) * tree_det(cols_set | A)
        if d:
            # Both off-diagonal blocks have n-1 rows/columns. Their block-swap sign
            # cancels the n-1 minus signs of the lower-left incidence block.
            exponent = sum(k < a for a in A for k in rows_set) + sum(
                k < a for a in A for k in cols_set
            )
            terms[tuple(int(i in A) for i in range(m))] = (-1) ** exponent * d
    return ctx.from_dict(terms)


def third_pair(vertices, edges, order):
    """The two signed Dodgson factors of D³ for arbitrary first edges."""
    a, b, c = order
    if len(set(order)) != 3:
        raise ValueError("three distinct edges required")
    return minor(vertices, edges, [a, c], [b, c]), minor(vertices, edges, [a], [b], [c])


def fourth(vertices, edges, order):
    """Obtain D⁴ by eliminating a fourth edge from the general Dodgson pair."""
    a, b, c, d = order
    if len(set(order)) != 4:
        raise ValueError("four distinct edges required")
    return resultant(*third_pair(vertices, edges, (a, b, c)), d)


def fifth(vertices, edges, order):
    a, b, c, d, e = order
    if len(set(order)) != 5:
        raise ValueError("five distinct edges required")
    return minor(vertices, edges, [a, b, e], [c, d, e]) * minor(
        vertices, edges, [a, c], [b, d], [e]
    ) - minor(vertices, edges, [a, c, e], [b, d, e]) * minor(
        vertices, edges, [a, b], [c, d], [e]
    )
