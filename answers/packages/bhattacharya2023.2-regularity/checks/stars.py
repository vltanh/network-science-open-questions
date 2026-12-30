"""Exact block graphon checks. Run with Python 3.11 or later."""

from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import isqrt


def check(weights, kernel):
    n = len(weights)
    assert sum(weights) == 1 and min(weights) > 0
    assert all(0 <= kernel[i][j] == kernel[j][i] <= 1
               for i, j in product(range(n), repeat=2))

    def mean(f):
        return sum(x * w for x, w in zip(f, weights, strict=True))

    def action(f):
        return [mean(x * y for x, y in zip(row, f, strict=True)) for row in kernel]

    d = action([1] * n)
    a, b = min(d), max(d)
    r2 = mean(x * x for x in d)
    for p in (2, 3, 4, 5, 13):
        leaves = action([x ** (p - 1) for x in d])
        profile = [x**p + p*t for x, t in zip(d, leaves)]
        assert mean(profile) == (p + 1) * mean(x**p for x in d)
        osc = max(profile) - min(profile)
        assert (osc == 0) == (a == b) or p >= 4
        low, high = a ** (p - 1), b ** (p - 1)
        gain = p * max(0, a+b-1) * (high-low)
        assert osc >= b**p - a**p + p*(b*low - a*high) + gain
        if p == 2:
            errors = [abs(x - 3*r2) for x in profile]
            rhs = mean(errors)
            diff = 2*r2 - rhs
            assert diff <= 0 or diff**2 <= 4*r2*mean(d)**2
            assert (diff >= 0 and diff**2 == 4*r2*mean(d)**2) == (a == b)

    r = F(isqrt(r2.numerator), isqrt(r2.denominator))
    if r*r == r2:
        h = [abs(x-r) for x in d]
        for s in range(1, 7):
            err = mean(x**s for x in errors)
            assert r**s * mean(x**s for x in h) <= 2**s * err
            assert mean(x**(2*s) for x in h) <= (2**s + 1) * err
    return rhs


def check_scalar():
    for i, j, k in product(range(-8, 25), range(9), range(9)):
        d, r, t = F(i, 8), F(j, 8), F(k, 8)
        u = max(d*r, t)
        lhs = (d-r)**2 + 2*d*max(d, r) + 2*r*r
        rhs = abs(d*d+2*t-3*r*r) + 2*u + 2*d*d
        assert lhs < rhs if d > r > 0 else lhs <= rhs


def check_blocks():
    cells = list(combinations_with_replacement(range(3), 2))
    for pattern in product([F(0), F(1, 2), F(1)], repeat=len(cells)):
        kernel = [[None]*3 for _ in range(3)]
        for (i, j), val in zip(cells, pattern):
            kernel[i][j] = kernel[j][i] = val
        for numerators in ([1, 1, 1], [1, 2, 5], [1, 30, 1000]):
            check([F(x, sum(numerators)) for x in numerators], kernel)


def check_sharpness():
    for m in [1, 2, 3, 10, 100, 10000]:
        c = F(1, 1+m*m)
        r = m*c
        rhs = check([c, 1-c], [[0, 1], [1, 0]])
        assert rhs == 2*r*r*(1-2*c)
        if m > 1:
            assert 2*r*r*(1-2*r)/rhs == F(m-1, m+1)


def check_roots():
    for p in range(4, 41):
        def boundary(z):
            return z**p + p*z - 1 - p*z**(p-1)

        low, high = F(2), F(p)
        assert boundary(low) < 0 < boundary(high)
        for _ in range(55):
            mid = (high+low)/2
            c = 1/(1+mid)
            x, y = 1-c, c
            diff = x**p - y**p + p*(x*y**(p-1) - y*x**(p-1))
            assert diff == c**p * boundary(mid)
            if diff <= 0:
                low = mid
            else:
                high = mid
        assert high-low < F(1, 10**14)
        assert boundary(low) <= 0 < boundary(high)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions to run the checks.")
    check_scalar()
    check_blocks()
    check_sharpness()
    check_roots()
    print("Truncation, block profiles, sharpness and root checks passed.")
