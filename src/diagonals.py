"""Integer critical-degree diagonals via root-of-unity filters and bounded CRT."""

from functools import cache
import subprocess

from sympy import isprime
from .pointcount import executable


@cache
def auxiliary(order, bound_bits):
    primes = []
    product = 1
    m = 2**29 // order * order + 1
    while product.bit_length() <= bound_bits + 1:
        m += order
        if not isprime(m):
            continue
        for g in range(2, m):
            z = pow(g, (m - 1) // order, m)
            if all(pow(z, i, m) != 1 for i in range(1, order)):
                break
        primes.append((m, z))
        product *= m
    return primes


def central(n, terms, r):
    if r < 1 or n < 1:
        raise ValueError("positive dimension and exponent required")
    if any(
        sum(e) != n or len(e) != n or any(i not in (0, 1, 2) for i in e)
        for _, e in terms
    ):
        raise ValueError("expected a critical homogeneous multiquadratic")
    if n == 1:
        return sum(c for c, _ in terms) ** r
    if not terms or any(all(e[j] == 0 for _, e in terms) for j in range(n)):
        return 0
    if len(terms) == 1:
        c, e = terms[0]
        return c**r if all(x == 1 for x in e) else 0
    if r == 1:
        return sum(c for c, e in terms if all(x == 1 for x in e))
    bound = sum(abs(c) for c, e in terms) ** r
    primes = auxiliary(r + 1, bound.bit_length())
    lines = []
    for m, z in primes:
        lines.append(f"{m} {z} {n} {r} {len(terms)}")
        lines.extend(" ".join(map(str, [c % m, *e])) for c, e in terms)
    result = subprocess.check_output(
        [executable("diagonal.cpp")], input="\n".join(lines) + "\n", text=True
    )
    value, mod = 0, 1
    for (prime, _), residue in zip(primes, result.split(), strict=True):
        value += mod * ((int(residue) - value) * pow(mod, -1, prime) % prime)
        mod *= prime
    if 2 * value > mod:
        value -= mod
    assert mod > 2 * bound and abs(value) <= bound
    return value


def ghost(diagonals):
    """j-th coefficient of T B'(T)/B(T), with B(0)=1."""
    traces = [0]
    for j, b in enumerate(diagonals, 1):
        traces.append(
            j * b - sum(traces[i] * diagonals[j - i - 1] for i in range(1, j))
        )
    return traces[-1]
