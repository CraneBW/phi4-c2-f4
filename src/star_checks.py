"""Literal degree-six projection on unreduced three-invariants of small completions."""

from .census import CERT, read_json, write_json
from .diagonals import central
from .graphs import mask_poly, star_masks
from .lifts import six_power_projection
from .reduction import terms_on


def build():
    table = read_json("census.json")
    graphs = {g["id"]: g for g in read_json("graphs.json")["graphs"]}
    out = []
    for g in table:
        n = graphs[g["id"]]["n"]
        if n > 7:
            continue
        for row in g["rows"]:
            if row["method"] != "brown":
                continue
            v = row["orbit"][0]
            a, b = star_masks(n, v, row["star"], row["edges"])
            N = len(row["edges"])
            F = mask_poly(a, N) * mask_poly(b, N)
            terms = terms_on(F, list(range(N)))
            full = six_power_projection(N, terms)
            diagonal = central(N, terms, 6)
            assert -full % 4 == row["c2"]["4"]
            out.append(
                dict(
                    id=g["id"],
                    v=v,
                    N=N,
                    b1=row["d3_diagonal"],
                    middle6=diagonal,
                    positive_multiple_sum_mod4=full,
                    off_diagonal_mod4=(full - diagonal) % 4,
                )
            )
    write_json(CERT / "star-projections.json", out)


def high_loop_direct(cached=None):
    """Brown reductions of two original ten-loop deletions, without triangle identities."""
    import json
    from .census import FIELDS
    from .pointcount import point_counts
    from .reduction import denominator
    from .verification import diagonal_row

    graph = next(g for g in read_json("graphs.json")["graphs"] if g["id"] == "P10,330")
    results = []
    for v in (0, 10):
        if cached is None:
            w = denominator(graph["n"], graph["edges"], v)
        else:
            w = json.loads((cached / f"P10,330-{v}.den").read_text())
        w.update(orbit=[v], method="brown")
        w["counts"] = point_counts(len(w["active"]), w["terms"], FIELDS)
        r = 3 + len(w["order"])
        w["c2"] = {q: (-1) ** r * z % int(q) for q, z in w["counts"].items()}
        coeff = diagonal_row(("P10,330", w))
        results.append(dict(id="P10,330", witness=w, central=coeff["central"]))
    write_json(CERT / "high-loop-direct.json", results)


if __name__ == "__main__":
    build()
