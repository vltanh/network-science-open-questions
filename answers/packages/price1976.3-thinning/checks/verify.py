"""Exact arithmetic tests for Price profiles, cutoffs and binomial sampling."""

from fractions import Fraction as F
from math import comb


def check(condition, detail):
    if not condition:
        raise AssertionError(detail)


def beta(n, c):
    """B(n,c) for integral n starting at one."""
    value = F(1, c)
    for i in range(1, n):
        value *= F(i, i + c)
    return value


def kernel(n, j, p):
    return comb(n, j) * p**j * (1 - p)**(n - j)


def finite(c, p, credit, cutoff):
    """An item count of n has score n+credit. Zero credit excludes n=0."""
    lo = int(credit == 0)
    x = {lo: F(1)}
    for n in range(lo, cutoff):
        x[n + 1] = x[n] * (n + credit) / (n + credit + c)
    y = [sum(x[n] * kernel(n, j, p) for n in range(max(lo, j), cutoff + 1))
         for j in range(cutoff + 1)]
    check(sum(y) == sum(x.values()), "mass")
    for j in range(1, cutoff + 1):
        tagged = sum(n * x[n] * kernel(n - 1, j - 1, p) for n in range(j, cutoff + 1))
        check(j * y[j] == p * tagged, "marked item")
    if p == 0:
        check(y[0] == sum(x.values()), "complete deletion")
        return []
    ratios = [(j + credit) * (y[j] / y[j+1] - 1) for j in range(lo, cutoff)]
    if p == 1:
        check(all(v == c for v in ratios), "full observation")
        return ratios
    d = 1 - credit
    if c >= d:
        check(all(v > c for v in ratios), "lower bound")
        for u, v, w in zip(ratios, ratios[1:], ratios[2:]):
            check(u > v or v < w, "unexpected turn")
    if ratios:
        r = cutoff - 1 + credit
        a = r + d
        u = (1 - p) / p
        check(ratios[-1] == c + (c + r * (a+1)) * u, "terminal estimate")
    if len(ratios) >= 2:
        s = y[-2] / y[-1]
        f = (r + a) * s + a * (r*s - 1)
        q = a * (r+1) * (a+1)
        observed = s * (ratios[-1] - ratios[-2])
        check(observed == f*u - q*u*u/2, "inversion polynomial")
        check(0 < q*u < f and observed > 0, "wrong quadratic branch")
    return ratios


def rising(a, k):
    result = F(1)
    for n in range(k):
        result *= F(a + n, n + 1)
    return result


def coefficient(c, d, j, n):
    s = j - 1 + d
    left = sum(comb(s + k, k) * beta(j + k, c) * rising(c - 1, n - k)
               for k in range(n + 1))
    right = sum(rising(c - d, k) * beta(j, c + k) * rising(s, n - k)
                for k in range(n + 1))
    check(left == right, "formal product coefficient")


def bounds(term, ratio, majorant, k=140):
    """Enclose a positive series whose successive ratios from index k are bounded."""
    t, total = term, term
    for i in range(k):
        t *= ratio(i)
        total += t
    r = majorant(k)
    check(0 < r < 1, "geometric bound")
    return total, total + t*r/(1-r)


def infinite(c, d, p):
    """Enclose both series using the beta recurrence and a geometric tail."""
    q = 1 - p
    cells = []
    for j in range(1, 9):
        s = j - 1 + d
        # Each ratio bound omits the decreasing beta factor.
        l, u = bounds(beta(j, c) * p**s, lambda i: q * F(s+i+1, i+1) * F(j+i, j+i+c),
                      lambda i: q * F(s+i+1, i+1))
        lm, um = bounds(beta(j, c) * p**(c-1),
                        lambda i: q * F(c-d+i, i+1) * F(c+i, j+c+i),
                        lambda i: q * F(c-d+i, i+1))
        check(l <= um and lm <= u, "disjoint enclosures")
        cells.append((l, u))
    previous = None
    for j, ((l, u), (ln, un)) in enumerate(zip(cells, cells[1:]), 1):
        low = j * (l/un - 1)
        high = j * (u/ln - 1)
        check(c < low and high <= c + q*c*(c-d)/(p*(j+1+c)), "infinite estimate")
        check(previous is None or high < previous, "infinite monotonicity")
        previous = low


def run():
    for credit in (F(0), F(1), F(1, 2), F(3, 2), F(3)):
        for c in (F(1, 3), F(1), F(2), F(7, 3), F(3)):
            for p in (F(0), F(1, 100), F(1, 2), F(99, 100), F(1)):
                for n in (1, 2, 3, 4, 9, 16):
                    finite(c, p, credit, n)
    check(finite(F(3), F(1, 2), F(1), 2) == [F(39, 7), F(12)], "terminal example")
    for p, sign in ((F(1, 2), 1), (F(99, 100), -1)):
        v = finite(F(3), p, F(1), 3)
        check((v[1] - v[0])*sign > 0, "intermediate tie")
    for d in (0, 1):
        for c in (F(3, 2), F(2), F(7, 3), F(4)):
            for j in (1, 2, 5, 12):
                for n in range(15):
                    coefficient(c, d, j, n)
        for c in (2, 3, 5):
            for p in (F(1, 3), F(1, 2), F(4, 5)):
                infinite(c, d, p)
    print("Sampling, size bias, recovery and mixture checks passed.")


if __name__ == "__main__":
    run()
