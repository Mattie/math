"""Finite checks of the two disk counts in Section 6. Python 3, standard library."""
from fractions import Fraction as F
from math import ceil, floor


def order(n, p):
    assert n
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def check(p, alpha, j):
    b = p**j
    e = ceil(2 * alpha * b)
    H = p**e
    m = H + b
    c = floor(j / alpha)
    if c % p == 0:
        c -= 1
    u = b - c
    D = ceil((e + j - 2) / alpha) - 1
    D -= (D - p) % (p*p)
    q = m - D
    assert 0 < u < b < q < H
    assert e > j and j >= 2

    # Each term represents a rational coefficient times A**k.
    g = [(b, 1, 0), (u, 1, 1)]
    f = [(q, 1, 0), (m, F(b, m), 0), (H + u, F(u, H + u), 1)]
    # Direct expansion of g' f'' - g'' f'. Collect before taking norms.
    W = {}
    for i, a, k in g:
        for t, z, l in f:
            key = (i + t - 3, k + l)
            W[key] = W.get(key, 0) + i*a*t*(t-1)*z - i*(i-1)*a*t*z
    assert len({i for i, k in W}) == len(W)
    terms = [(i, a, k) for (i, k), a in W.items() if a]
    for delta in (F(1, 3), F(1, 2), F(2, 3)):
        vA = j - alpha*c + delta
        def last(poly, slope):
            return max((i*slope - order(a.numerator, p)
                        + order(a.denominator, p) - k*vA, i)
                       for i, a, k in poly)[1]
        assert last(f, 0) == m
        assert last(terms, alpha) == q + u - 3
        assert m - 2 - last(terms, alpha) == D - b + c + 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to run the checks")
    count = 0
    for p, js in [(2, range(5, 13)), (3, range(4, 8)), (5, range(4, 6)), (7, [4])]:
        for alpha in map(F, ["1/2", "4/5", "1", "3/2", "7/4"]):
            for j in js:
                check(p, alpha, j)
                count += 3
    print(f"{count} witness checks passed")
