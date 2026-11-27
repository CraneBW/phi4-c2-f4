"""Small, fully independent checks of the mixed-characteristic theorems."""

from .census import CERT, write_json
from .diagonals import central, ghost
from .lifts import characteristic, lifted_zeros
from .pointcount import point_counts


def build():
    examples = [
        ("conic", 2, [[1, [2, 0]], [1, [1, 1]], [1, [0, 2]]]),
        ("cubic", 3, [[1, [2, 1, 0]], [1, [0, 2, 1]], [1, [1, 0, 2]], [-3, [1, 1, 1]]]),
        (
            "signed",
            3,
            [[-3, [2, 1, 0]], [4, [1, 0, 2]], [2, [1, 1, 1]], [5, [0, 2, 1]]],
        ),
        ("absent", 3, [[1, [2, 1, 0]]]),
        ("zero", 2, []),
    ]
    table = []
    for name, n, terms in examples:
        qs = [2, 3, 4, 5, 8, 9, 16, 25, 27]
        counts = point_counts(n, terms, qs)
        exponents = {
            p**j - 1
            for q in qs
            for p, s in [characteristic(q)]
            for j in range(1, s + 1)
        }
        diag = {str(k): central(n, terms, k) for k in sorted(exponents)}
        for q in qs:
            p, s = characteristic(q)
            value = ghost([diag[str(p**j - 1)] for j in range(1, s + 1)])
            assert (counts[str(q)] - (-1) ** (n + 1) * value) % q == 0
            if q <= 9:
                assert lifted_zeros(n, terms, q) == counts[str(q)] % q
        table.append(dict(id=name, n=n, terms=terms, counts=counts, central=diag))
    write_json(CERT / "polynomials.json", table)


if __name__ == "__main__":
    build()
