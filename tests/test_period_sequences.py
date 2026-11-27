from math import comb

import pytest

from src.census import read_json
from src.digit_blocks import diagonal_residue, obstructions
from src.graphs import decompletion, kirchhoff, symanzik
from src.pencil import certificate, field_and_ring, martin_fibre


@pytest.mark.parametrize("q", [2, 4, 8, 9, 16, 25, 27])
def test_digit_criterion_against_exact_coefficients(q):
    # [x^r y^r] (2x²-xy+3y²)^r, including internal zeros in the base-p expansion of r.
    def exact(n):
        return sum(
            comb(n, 2 * j) * comb(2 * j, j) * 6**j * (-1) ** (n - 2 * j)
            for j in range(n // 2 + 1)
        )

    prefix = [exact(i) % q for i in range(q)]
    for n in [0, 1, q - 1, q, q + 1, 2 * q, 2 * q + 1, q * q, q * q + q + 1, 107]:
        assert diagonal_residue(prefix, n) == exact(n) % q


def test_infinite_sequence_obstruction_certificates():
    groups = read_json("diagonal-obstructions.json")
    assert groups == obstructions()
    assert [[r["c2"] for r in g["graphs"]] for g in groups] == [
        [3, 0],
        [1, 7],
        [7, 1],
        [8, 0, 5],
    ]
    assert [r["c2_F5"] for r in groups[1]["prime_comparison"]] == [1, 0]
    for group in groups:
        rows = group["graphs"]
        if group["q"] == 9 or rows[0]["id"] == "P4,1":
            assert len({tuple(r["martin_initial"]) for r in rows}) == 1
    # Extra published coefficients extend beyond the finite source prefix.
    for r in read_json("martin.json"):
        ds = [1] + [
            r["full_diagonals"][str(t)] for t in range(1, len(r["full_diagonals"]) + 1)
        ]
        assert all(d % 4 == 0 for d in ds[1:])
        for q in [4, 8, 9]:
            if q <= len(ds):
                assert [diagonal_residue(ds[:q], i) for i in range(len(ds))] == [
                    d % q for d in ds
                ]


def test_twisted_teichmuller_pencil_all_parameters():
    data = read_json("pencil.json")
    assert data == certificate()
    assert sum(len(r["counts"]) for r in data["direct"]) == 173
    eight = data["eight_loops"]
    assert sum(len(x) for g in eight.values() for x in g.values()) == 984
    assert eight["P8,36"]["8"] == eight["P8,37"]["8"]
    assert eight["P8,4"]["9"] == eight["P8,16"]["9"] == eight["P8,38"]["9"]
    q = 9
    ds = [comb(2 * i, i) ** 2 for i in range(q)]
    # Scalar multiples of the same parameter, including nonscalar coordinates.
    field, _, _ = field_and_ring(q)
    el = [field([i % 3, i // 3]) for i in range(q)]
    expected = next(
        r["residues"] for r in data["direct"] if r["q"] == q and r["id"] == "(2, 2, 0)"
    )
    for a in range(q):
        for b in range(q):
            for_i = el.index(el[b] / el[a]) if a else q
            assert martin_fibre(q, 4, ds, a, b) == (expected[for_i] if a or b else 0)


def test_kirchhoff_tree_and_complement_duality():
    row = read_json("graphs.json")["graphs"][0]
    vs, es = decompletion(row["n"], row["edges"], 0)
    psi, tree = symanzik(vs, es), kirchhoff(vs, es)
    assert {tuple(1 - i for i in e): int(c) for e, c in psi.terms()} == tree.to_dict()
    m = len(es)
    for r in [1, 2, 3]:
        assert (psi ** (2 * r))[(r,) * m] == (tree ** (2 * r))[(r,) * m]


def test_multigraph_subdivergences_at_all_four_orders():
    from collections import Counter
    from src.subdivergences import certificate as multigraphs

    results = read_json("multigraphs.json")
    assert results == multigraphs()
    assert Counter(g["n"] for g in results) == {6: 3, 7: 3, 8: 3, 9: 3}
    for g in results:
        if g["family"] == "one-double":
            assert {r["reason"] for r in g["rows"]} == {"cut", "cycle"}
