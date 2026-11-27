from itertools import product
from random import Random

from flint import fq_default_ctx
import pytest

from src.census import read_json
from src.diagonals import central, ghost
from src.dodgson import fifth, minor
from src.graphs import context, decompletion, mask_poly, star_masks, stars, symanzik
from src.lifts import characteristic, folded_sum, lifted_zeros, six_power_projection
from src.martin import martin, martin_diagonal
from src.pointcount import point_counts
from src.reduction import reduce_pair, resultant, terms_on


def ff_count(n, terms, q):
    """Independent direct enumeration, using FLINT finite fields with a Conway basis."""
    p, s = characteristic(q)
    field = fq_default_ctx(p, s, "t")
    elements = [field(list(e)) for e in product(range(p), repeat=s)]
    count = 0
    for point in product(elements, repeat=n):
        total = field.zero()
        for c, e in terms:
            term = field(c)
            for x, power in zip(point, e):
                if power:
                    term *= x**power
            total += term
        count += total.is_zero()
    return count


@pytest.mark.parametrize("q", [2, 3, 4, 5, 8, 9, 16, 25, 27])
def test_fields_general_theorems_and_signed_lifts(q):
    p, s = characteristic(q)
    terms = [[1, [2, 0]], [-3, [1, 1]], [2, [0, 2]]]
    actual = ff_count(2, terms, q)
    assert actual == point_counts(2, terms, [q])[str(q)]
    b = [central(2, terms, p**j - 1) for j in range(1, s + 1)]
    assert -ghost(b) % q == actual % q
    a, k = s, 0
    while a % p == 0:
        a //= p
        k += 1
    assert (actual + b[0] ** s) % p ** (k + 1) == 0
    assert lifted_zeros(2, terms, q) == actual % q
    # Lower degree terms and constants are included in the theorem's affine domain.
    shifted = terms + [[1, [0, 1]], [-1, [0, 0]]]
    assert ff_count(2, shifted, q) % q == actual % q


def test_multiquadratic_not_required():
    for q in [4, 8, 9]:
        f = [
            [1, [3, 0, 0]],
            [1, [0, 3, 0]],
            [1, [0, 0, 3]],
            [1, [1, 1, 1]],
            [2, [0, 0, 0]],
        ]
        p, s = characteristic(q)
        F = context(3).from_dict({tuple(e): c for c, e in f})
        b = [int((F ** (p**j - 1))[(p**j - 1,) * 3]) for j in range(1, s + 1)]
        assert ff_count(3, f, q) % q == ghost(b) % q


def test_integer_crt_and_exact_power_projection():
    assert central(1, [[2, [1]], [-3, [1]]], 7) == -1
    rng = Random(7429)
    for n in (2, 3, 4):
        c = context(n)
        es = [e for e in product(range(3), repeat=n) if sum(e) == n]
        F = c.from_dict({e: rng.randrange(-8, 8) for e in es})
        terms = terms_on(F, list(range(n)))
        for r in (1, 2, 3, 6, 7, 8):
            assert central(n, terms, r) == (F**r)[(r,) * n]
        assert six_power_projection(n, terms) == folded_sum(n, terms, 4)
    assert lifted_zeros(1, [], 4) == 0
    assert lifted_zeros(2, [[7, [0, 0]]], 9) == 0
    with pytest.raises(ValueError):
        characteristic(6)


@pytest.mark.parametrize("name", ["P3,1", "P4,1", "P7,11"])
def test_graph_matrix_and_fifth_invariant(name):
    g = next(g for g in read_json("graphs.json")["graphs"] if g["id"] == name)
    n, v = g["n"], 0
    V, E = decompletion(n, g["edges"], v)
    assert minor(V, E, [], []) == symanzik(V, E)
    star, he = stars(n, g["edges"], v)[0]
    T, P = star_masks(n, v, star, he)
    N = len(he)
    left, right = mask_poly(T, N), mask_poly(P, N)
    order, active, final = reduce_pair(left, right)
    # Take the first two eliminated edges of the forest recursion.
    if len(order) >= 2:
        first = [i for i, e in enumerate(E) if star[0] in e]
        order5 = first + [E.index(he[i]) for i in order[:2]]
        D = fifth(V, E, order5)
        # Reconstruct the fourth step and factor it for the fifth only.
        from src.reduction import linear_pair

        D4 = resultant(left, right, order[0])
        if D4.degrees()[order[1]] == 1:
            D5 = D4.derivative(order[1])
        else:
            unit, fac = D4.factor()
            D5 = resultant(*linear_pair(fac, order[1], unit), order[1])
        kept = [i for i in range(len(E)) if i not in order5]
        dt = {tuple(e[j] for j in kept): int(a) for e, a in D.terms()}
        ft = {
            tuple(e[j] for j in range(N) if j not in order[:2]): int(a)
            for e, a in D5.terms()
        }
        assert dt == ft or dt == {e: -a for e, a in ft.items()}


def test_four_vertex_equal_sequences_distinct_counts():
    for r in range(1, 9):
        from math import factorial

        for weights in [(2, 1, 1), (2, 2, 0)]:
            edges = [
                e
                for count, pair in zip(
                    weights, [[(0, 1), (2, 3)], [(0, 2), (1, 3)], [(0, 3), (1, 2)]]
                )
                for e in pair
                for i in range(count)
            ]
            assert martin(4, edges, r) == factorial(2 * r)
            if r <= 3:
                assert martin_diagonal(4, edges, r) == factorial(2 * r)


def test_stored_polynomial_examples():
    for row in read_json("polynomials.json"):
        qs = list(map(int, row["counts"]))
        assert point_counts(row["n"], row["terms"], qs) == row["counts"]
        assert {
            k: central(row["n"], row["terms"], int(k)) for k in row["central"]
        } == row["central"]
        for q in qs:
            p, s = characteristic(q)
            b = [row["central"][str(p**j - 1)] for j in range(1, s + 1)]
            assert ((-1) ** (row["n"] + 1) * ghost(b) - row["counts"][str(q)]) % q == 0


def test_arbitrary_edge_dodgson_denominators_at_prime_powers():
    from src.dodgson import third_pair, fourth

    for name in ["P3,1", "P4,1"]:
        graph = next(g for g in read_json("graphs.json")["graphs"] if g["id"] == name)
        vs, es = decompletion(graph["n"], graph["edges"], 0)
        order = [1, 4, 0, 3, 2]
        a, b = third_pair(vs, es, order[:3])
        for k, poly in [
            (3, a * b),
            (4, fourth(vs, es, order[:4])),
            (5, fifth(vs, es, order)),
        ]:
            active = [i for i in range(len(es)) if i not in order[:k]]
            qs = [2, 4, 8, 9]
            values = point_counts(len(active), terms_on(poly, active), qs)
            assert all((-1) ** k * values[str(q)] % q == q - 1 for q in qs)


def test_cold_native_build(tmp_path, monkeypatch):
    import tempfile
    from src.pointcount import executable

    monkeypatch.setattr(tempfile, "tempdir", str(tmp_path))
    f = [[1, [2, 0]], [1, [1, 1]], [1, [0, 2]]]
    assert point_counts(2, f, [4, 8, 9]) == {"4": 7, "8": 1, "9": 9}
    assert central(2, f, 3) == 7
    assert all(executable(s).is_file() for s in ["count.cpp", "diagonal.cpp"])
