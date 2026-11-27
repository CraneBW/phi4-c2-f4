"""The graph pencil A·prod(x_e)+B·Psi² over arbitrary finite-field parameters."""

from functools import cache
from itertools import product
from math import comb

from flint import fmpz_mod_poly_ctx, fq_default_ctx

from .census import CERT, read_json, write_json
from .graphs import decompletion, forest_masks
from .lifts import characteristic


def digits(i, p, s):
    return [(i // p**j) % p for j in range(s)]


@cache
def field_and_ring(q):
    p, s = characteristic(q)
    field = fq_default_ctx(p, s, "t")
    ring = fmpz_mod_poly_ctx(q)
    modulus = ring(list(map(int, field.modulus().coeffs())))
    return field, ring, modulus


def martin_fibre(q, m, diagonals, a, b):
    """Affine zero count modulo q from d[0:q], with field parameters in base-p digits."""
    p, s = characteristic(q)
    if m < 1 or len(diagonals) < q or not (0 <= a < q and 0 <= b < q):
        raise ValueError(
            "expected positive dimension, d_0 through d_(q-1), and field elements"
        )
    _, ring, h = field_and_ring(q)

    def conjugates(code):
        lift = pow(ring(digits(code, p, s)), q, h)
        return [pow(lift, p**j, h) for j in range(s)]

    aa, bb = conjugates(a), conjugates(b)

    @cache
    def block(j, length):
        d = p**length - 1
        out = ring.zero()
        for i in range(d + 1):
            weight = comb(d, i) * diagonals[i] % q
            if weight:
                out += weight * pow(aa[j], d - i, h) * pow(bb[j], i, h)
        return out % h

    total = ring.zero()
    for mask in range(1, 1 << s):
        cuts = [i for i in range(s) if mask & (1 << i)]
        value = ring.one()
        for i, j in enumerate(cuts):
            length = (cuts[(i + 1) % len(cuts)] - j) % s or s
            value = value * block(j, length) % h
        total += value * (-1) ** (len(cuts) - 1)
    total *= (-1) ** (m + 1)
    assert total.degree() <= 0  # the alternating sum is an ordinary integer residue
    return int(total[0])


def parameter_list(q):
    return [(1, i) for i in range(q)] + [(0, 1)]


def all_fibres(q, m, diagonals):
    """Order the projective parameter line by (1,t) followed by (0,1)."""
    return [martin_fibre(q, m, diagonals, a, b) for a, b in parameter_list(q)]


def direct_fibres(n, edges, v, q):
    """Direct exact affine counts from the original tree masks in the residue field."""
    p, s = characteristic(q)
    field, _, _ = field_and_ring(q)
    elements = [field(digits(i, p, s)) for i in range(q)]

    def code(x):
        return sum(int(c) * p**j for j, c in enumerate(x.to_list()))

    add = [[code(x + y) for y in elements] for x in elements]
    mul = [[code(x * y) for y in elements] for x in elements]
    ratio = [
        [code(-x / y) if not y.is_zero() else 0 for y in elements] for x in elements
    ]
    vs, es = decompletion(n, edges, v)
    m = len(es)
    masks = forest_masks(vs, es, [[min(vs)]])
    full = (1 << m) - 1
    needed = {full, *masks}
    for mask in tuple(needed):
        while mask:
            mask &= mask - 1
            needed.add(mask)
    index = {t: i for i, t in enumerate(sorted(needed))}
    steps = [
        (index[t ^ (t & -t)], (t & -t).bit_length() - 1) for t in sorted(needed) if t
    ]
    summands = [index[t] for t in masks]
    monomials = [1] * len(needed)
    counts = [0] * q
    # The origin belongs to all fibres for these critical graphs.
    common, infinity = 1, 1
    for j in range(m):
        prefix = (0,) * j + (1,)
        for tail in product(range(q), repeat=m - j - 1):
            x = prefix + tail
            for k, (old, pos) in enumerate(steps, 1):
                monomials[k] = mul[monomials[old]][x[pos]]
            psi = 0
            for idx in summands:
                psi = add[psi][monomials[idx]]
            u, v2 = monomials[index[full]], mul[psi][psi]
            if v2:
                counts[ratio[u][v2]] += q - 1
            else:
                infinity += q - 1
                if not u:
                    common += q - 1
    return [c + common for c in counts] + [infinity]


def certificate():
    graphs = {g["id"]: g for g in read_json("graphs.json")["graphs"]}
    primary = {r["id"]: r for r in read_json("martin.json")}
    small = []
    for weights in [(2, 2, 0), (2, 1, 1)]:
        pairs = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
        edges = [e for k, pair in zip(weights, pairs) for e in pair for _ in range(k)]
        ds = [comb(2 * i, i) ** 2 for i in range(25)]
        small.append(
            (str(weights), 4, [list(e) for e in edges], 0, (4, 8, 9, 16, 25), ds)
        )
    for name, vertices, fields in [
        ("P3,1", [0], (4, 8, 9)),
        ("P4,1", [0], (4,)),
        ("multi6-cut", [0, 2], (4,)),
    ]:
        g = graphs[name]
        if name in primary:
            diags = primary[name]["full_diagonals"]
            ds = [1] + [diags[str(r)] for r in range(1, max(fields))]
        else:
            from math import factorial
            from .martin import martin

            m = 2 * (g["n"] - 2)
            ds = [1] + [
                martin(g["n"], g["edges"], i) * factorial(2 * i) // factorial(i) ** m
                for i in range(1, max(fields))
            ]
        small.extend((name, g["n"], g["edges"], v, fields, ds) for v in vertices)
    direct = []
    for name, n, edges, v, qs, ds in small:
        for q in qs:
            counts = direct_fibres(n, edges, v, q)
            residues = all_fibres(q, 2 * (n - 2), ds)
            assert residues == [c % q for c in counts]
            direct.append(
                dict(
                    id=name,
                    n=n,
                    edges=edges,
                    v=v,
                    q=q,
                    counts=counts,
                    residues=residues,
                )
            )
    eight = {}
    for name, row in primary.items():
        if name.startswith("P8,"):
            ds = [1] + [int(row["full_diagonals"][str(i)]) for i in range(1, 9)]
            eight[name] = {str(q): all_fibres(q, 16, ds) for q in (4, 8, 9)}
    result = dict(
        parameters="(1,t), t=0,...,q-1 in Conway polynomial basis, then (0,1)",
        direct=direct,
        eight_loops=eight,
    )
    return result


if __name__ == "__main__":
    write_json(CERT / "pencil.json", certificate())
