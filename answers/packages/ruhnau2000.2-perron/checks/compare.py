"""Exact arithmetic for the finite comparisons. Run with assertions enabled."""

from fractions import Fraction as Q
from functools import cache

if not __debug__:
    raise RuntimeError("Run without -O")


@cache
def path(m, x):
    """First weight, total, profile and its derivative."""
    r = h = dr = dh = Q(0)
    for _ in range(m):
        r = 1 / (x - r)
        dr = (dr - 1) * r**2
        dh = dr * (1 + h) + r * dh
        h = r * (1 + h)
    return r, h, 1 + x + h - r, 1 + dh - dr


def F(m, x):
    return path(m, x)[2]


def sign(d, m, x):
    return x - (d - 1) / x - path(m, x)[0]


b = Q(5, 2)
upper = {n: Q(u, 1000) for n, u in enumerate(
    (0, 0, 0, 2415, 2733, 3001, 3237, 3450, 3646, 3828, 4000)) if n >= 3}
for n in range(3, 9):
    assert (upper[n] - 1)**2 > n - 1
assert (upper[9] - 1)**2 < 8
assert sign(6, 2, Q('2.48')) < 0
assert 1 + Q('2.48') + 1/(b*b-1) > upper[8]
c = Q('2.4975')
assert sign(6, 3, c) > 0 and F(3, c) < upper[9]


def low_radius():
    for d in [2, 3]:
        for n in range(d+2, 11):
            assert (upper[n] - 1 - Q(n-d-1, 3))**2 < d
    assert Q('2.237')**2 > 5
    for n in range(4, 11):
        for i in range(2000, 2237):
            a, t = Q(i, 1000), Q(i+1, 1000)
            assert 1 + a + path(2, t)[0] * path(max(1, n-5), t)[1] > upper[n]


def low_degree():
    y = [233, 241, 245, 247, 248]
    for n in [7, 8]:
        x = Q('2.23')
        assert x*x < 5 and path(n-5, x)[3] > 0 and F(n-5, x) > upper[n]
    for n in range(9, 30):
        a = Q(y[n-9] if n < 14 else 249, 100)
        L = n-5
        assert path(L, a)[3] < 0 < path(L, b)[3]
        assert F(L, b) - (b-a)*path(L, b)[3] > F(L-1, b)


def high_degree():
    for d, x in [(7, Q('2.676')), (8, Q('2.85'))]:
        assert sign(d, 2, x) < 0
        for n in range(d+2, 12):
            assert F(n-d, x) > F(n-6, b)
        assert F(12-d, x) > 4


low_radius()
low_degree()
high_degree()
print("Finite Perron comparisons passed.")
