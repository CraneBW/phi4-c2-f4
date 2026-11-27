"""Exact coefficient extraction over Z/p^s in the quotient x_i^q = x_i."""


def characteristic(q):
    for p in range(2, q + 1):
        if q % p == 0:
            u, s = q, 0
            while u % p == 0:
                u //= p
                s += 1
            if u == 1:
                return p, s
            break
    raise ValueError("expected a prime power")


def folded_sum(n, terms, q):
    """Top coefficient of F^((q-1)p^(s-1)); exponent zero is a separate class."""
    p, s = characteristic(q)
    top = (q - 1,) * n
    zero = (0,) * n

    def fold(x):
        return 0 if x == 0 else 1 + (x - 1) % (q - 1)

    def multiply(a, b):
        out = {}
        for u, cu in a.items():
            for v, cv in b.items():
                w = tuple(fold(i + j) for i, j in zip(u, v))
                out[w] = (out.get(w, 0) + cu * cv) % q
        return {e: c for e, c in out.items() if c}

    base = {}
    for c, e in terms:
        w = tuple(map(fold, e))
        base[w] = (base.get(w, 0) + c) % q
    result = {zero: 1}
    exponent = (q - 1) * p ** (s - 1)
    while exponent:
        if exponent & 1:
            result = multiply(result, base)
        exponent >>= 1
        if exponent:
            base = multiply(base, base)
    return result.get(top, 0)


def lifted_zeros(n, terms, q):
    if n < 1:
        raise ValueError("the positive-support formula assumes a nonempty affine space")
    return (-1) ** (n + 1) * folded_sum(n, terms, q) % q


def six_power_projection(n, terms):
    """Literal sixth-power projection in GR(4,2), on a tensor grid of Teichmüller points.

    Each coordinate functional averages on the three roots of unity then subtracts
    evaluation at zero. All four weights are 3 in Z/4.
    """
    import numpy as np

    add = np.zeros((16, 16), dtype=np.uint8)
    mul = add.copy()
    for a in range(16):
        x, y = a % 4, a // 4
        for b in range(16):
            z, w = b % 4, b // 4
            add[a, b] = (x + z) % 4 + 4 * ((y + w) % 4)
            mul[a, b] = (x * z - y * w) % 4 + 4 * ((x * w + y * z - y * w) % 4)
    grid = np.array([0, 1, 4, 15], dtype=np.uint8)
    axes = []
    for i in range(n):
        shape = [1] * n
        shape[i] = 4
        x = grid.reshape(shape)
        axes.append((1, x, mul[x, x]))
    evaluated = np.zeros((4,) * n, dtype=np.uint8)
    for c, e in terms:
        term = c % 4
        for i, k in enumerate(e):
            if k:
                term = mul[term, axes[i][k]]
        evaluated = add[evaluated, term]
    squares = mul[evaluated, evaluated]
    sixth = mul[mul[squares, squares], squares]
    assert int((sixth // 4).sum(dtype=np.uint64)) % 4 == 0
    return 3**n * int((sixth % 4).sum(dtype=np.uint64)) % 4
