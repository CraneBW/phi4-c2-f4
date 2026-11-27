"""Integer Brown denominator reduction starting at the tree/forest pair of a star."""

from .graphs import mask_poly, star_masks, stars


def resultant(left, right, i):
    a, c = left.derivative(i), right.derivative(i)
    b, d = left.subs({i: 0}), right.subs({i: 0})
    return a * d - b * c


def linear_pair(factors, i, unit):
    groups = [[], []]
    for f, exponent in factors:
        deg = f.degrees()[i]
        if deg and (deg > 1 or exponent > 2):
            return None
        for _ in range(exponent):
            if deg:
                if groups[1]:
                    return None
                groups[bool(groups[0])].append(f)
    first = factors[0][0].context().constant(unit)
    second = first.context().constant(1)
    for f in groups[0]:
        first *= f
    for f in groups[1]:
        second *= f
    for f, exponent in factors:
        if f.degrees()[i] == 0:
            first *= f**exponent
    return first, second


def reduce_pair(left, right, preferred=()):
    n = left.context().nvars()
    active = list(range(n))
    order = []
    # The initial factors are known even when expanding their product is expensive.
    poly = None
    while len(active) > 1:
        if poly is None:
            if not left or not right:
                poly = left * right
                break
            candidates = []
            for i in active:
                a, c = left.derivative(i), right.derivative(i)
                nb, nd = len(left) - len(a), len(right) - len(c)
                candidates.append((len(a) * nd + len(c) * nb, i))
            if preferred:
                i = preferred[0]
            else:
                _, i = min(candidates)
            poly = resultant(left, right, i)
        else:
            if not poly:
                break
            degrees = poly.degrees()
            # An unused variable makes the point count divisible by q at this step.
            if any(degrees[i] == 0 for i in active):
                break
            simple = [i for i in active if degrees[i] == 1]
            fixed = preferred[len(order)] if len(order) < len(preferred) else None
            if simple and (fixed is None or fixed in simple):
                i = (
                    fixed
                    if fixed is not None
                    else min(simple, key=lambda j: len(poly.derivative(j)))
                )
                poly = poly.derivative(i)
            else:
                unit, factors = poly.factor()
                candidates = []
                for j in [fixed] if fixed is not None else active:
                    pair = linear_pair(factors, j, unit)
                    if pair is not None:
                        a, b = pair
                        na, nb = len(a.derivative(j)), len(b.derivative(j))
                        score = na * (len(b) - nb) + nb * (len(a) - na)
                        candidates.append((score, j, a, b))
                if not candidates:
                    break
                _, i, a, b = min(candidates, key=lambda item: item[:2])
                poly = resultant(a, b, i)
        order.append(i)
        active.remove(i)
    if poly is None:
        poly = left * right
    return order, active, poly


def terms_on(poly, active):
    return sorted([[int(c), [int(exp[i]) for i in active]] for exp, c in poly.terms()])


def denominator(n, edges, v, choice=0, preferred=()):
    star, hedges = stars(n, edges, v)[choice]
    tree, forest = star_masks(n, v, star, hedges)
    size = len(hedges)
    full = (1 << size) - 1
    forest_set = set(forest)
    diagonal = sum(full ^ t in forest_set for t in tree)
    order, active, poly = reduce_pair(
        mask_poly(tree, size), mask_poly(forest, size), preferred
    )
    return dict(
        star=list(star),
        edges=hedges,
        order=order,
        active=active,
        terms=terms_on(poly, active),
        d3_diagonal=diagonal,
    )
