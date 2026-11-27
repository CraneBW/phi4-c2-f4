"""Reconstruction of every critical diagonal modulo q from the first q terms."""

from functools import cache

from .census import CERT, read_json, write_json
from .lifts import characteristic
from .pointcount import point_counts


def diagonal_residue(prefix, n):
    """Compute B(n) modulo p^s, given B(0), ..., B(p^s-1) at that precision."""
    q = len(prefix)
    p, s = characteristic(q)
    if n < 0 or prefix[0] % q != 1:
        raise ValueError("expected a nonnegative exponent and B(0)=1")
    digits = []
    while n:
        n, d = divmod(n, p)
        digits.append(d)

    def number(word):
        return sum(d * p**j for j, d in enumerate(word))

    @cache
    def atom(word):
        # The tail can already be summed over all its decompositions.
        end = len(word)
        return (
            prefix[number(word)]
            - sum(atom(word[:i]) * prefix[number(word[i:])] for i in range(1, end))
        ) % q

    values = [0] * (len(digits) + 1)
    values[-1] = 1
    for left in reversed(range(len(digits))):
        for right in range(left + 1, min(left + s, len(digits)) + 1):
            values[left] += atom(tuple(digits[left:right])) * values[right]
        values[left] %= q
    return values[0]


def obstructions():
    martins = {r["id"]: r for r in read_json("martin.json")}
    census = {r["id"]: r for r in read_json("census.json")}
    groups = [
        (4, ["P8,1", "P8,5"]),
        (8, ["P8,36", "P8,37"]),
        (8, ["P4,1", "P7,11"]),
        (9, ["P8,4", "P8,16", "P8,38"]),
    ]
    result = []
    for q, names in groups:
        p, _ = characteristic(q)
        rows = []
        for name in names:
            row = martins[name]
            prefix = [1] + [row["full_diagonals"][str(i)] % q for i in range(1, q)]
            martin_initial = [row["source_M"][str(i)] % q for i in range(1, p)]
            rows.append(
                dict(
                    id=name,
                    dimension=2 * int(name[1:].split(",")[0]),
                    diagonals=prefix,
                    martin_initial=martin_initial,
                    c2=census[name]["rows"][0]["c2"][str(q)],
                )
            )
        assert len({tuple(r["diagonals"]) for r in rows}) == 1
        assert len({r["c2"] for r in rows}) == len(rows)
        entry = dict(q=q, graphs=rows)
        if names == ["P8,36", "P8,37"]:
            comparison = []
            for name in names:
                r = census[name]["rows"][0]
                count = point_counts(len(r["active"]), r["terms"], [5])["5"]
                comparison.append(
                    dict(
                        id=name,
                        orbit=r["orbit"],
                        count_F5=count,
                        c2_F5=(-1) ** (3 + len(r["order"])) * count % 5,
                    )
                )
            entry["prime_comparison"] = comparison
        result.append(entry)
    return result


if __name__ == "__main__":
    write_json(CERT / "diagonal-obstructions.json", obstructions())
