"""Exact checks for marked kernel sampling and skipped deficiency levels."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement
from math import comb, factorial as fac, gamma, prod


def signatures(n, edges):
    """Peel the 2-core and return the excess and deficiency."""
    degree = [0] * n
    for i, j in edges:
        degree[i] += 1
        degree[j] += 1
    while 1 in degree:
        i = degree.index(1)
        for u, v in edges:
            if i == u and degree[v] or i == v and degree[u]:
                degree[u] -= 1
                degree[v] -= 1
                break
        else:
            raise AssertionError("Leaf without a surviving edge")
    return (sum(max(x-2, 0) for x in degree) // 2,
            sum(max(x-3, 0) for x in degree))


def direct(n, m):
    """Sum ordered edge histories, grouped by their final multiset."""
    pairs = list(combinations_with_replacement(range(n), 2))
    out = Counter()
    for edges in combinations_with_replacement(pairs, m):
        r, j = signatures(n, edges)
        if not j:
            continue
        number = (fac(m) * 2**sum(u != v for u, v in edges)
                  // prod(fac(c) for c in Counter(edges).values()))
        for i in range(m):
            before = signatures(n, edges[:i]+edges[i+1:])[1]
            assert 0 <= j-before <= 2
            for loss in range(1, j-before+1):
                out[r, j, loss] += number
    return {key: Q(z, m*n**(2*m)) for key, z in out.items()}


def partitions(total, minimum=1):
    if not total:
        yield ()
    for s in range(minimum, total+1):
        for t in partitions(total-s, s):
            yield (s,) + t


@cache
def kernel(r, j, loss):
    """Return 2^e times the compensated count with a distinguished path."""
    v, e = 2*r-j, 3*r-j
    L = 2*e
    total = Q(0)
    for offsets in partitions(j):
        n3 = v - len(offsets)
        if n3 < 0:
            continue
        n4, high = offsets.count(1), L - 3*n3
        if loss == 1:
            mean = (Q(comb(L, 2)-comb(L-high, 2), L-1)
                    + Q(3*n3*high, (L-1)*(L-3)))
        else:
            mean = Q(comb(high, 2)-6*n4, L-1)
        den = fac(n3) * 6**n3
        for s, count in Counter(offsets).items():
            den *= fac(count) * fac(3+s)**count
        total += mean / den
    return total * fac(L) / fac(e)


def series(n, c, e, k):
    """Return 2^k k! times [z^k] exp(nz) (1-z/2)^c (1-z)^(-e-1/2)."""
    a, b = 2*n-c+2*e+1, -6*n+2*c-2*e-1
    u, v, w = 0, 0, 1
    for i in range(k):
        u, v, w = v, w, (a+3*i)*w + i*(b-2*i+2)*v + 4*n*i*(i-1)*u
    return w


def probability(n, m, r, j, loss):
    e, c = 3*r-j, n-m+r
    if not (0 < j < 2*r and c >= 0 and m >= e):
        return Q(0)
    return (kernel(r, j, loss)
            * Q(series(n, c, e, m-e)*fac(m-1)*fac(n),
                fac(c)*fac(m-e)*n**(2*m)))


def formula(n, m):
    out = {}
    for r in range(1, m):
        for j in range(1, 2*r):
            for loss in range(1, min(j, 2)+1):
                p = probability(n, m, r, j, loss)
                if p:
                    out[r, j, loss] = p
    return out


def overshoot(n, d):
    mass = [Q(0), Q(0)]
    for loss in [1, 2]:
        j = d + loss
        for r in range(j//2+1, (n+j)//2+1):
            for m in range(3*r-j, n+r+1):
                p = probability(n, m, r, j, loss)
                assert p >= 0
                mass[loss-1] += p
    assert sum(mass) == 1
    return mass[1]


def main():
    for n in range(1, 5):
        for m in range(1, 8):
            assert direct(n, m) == formula(n, m), (n, m)
    assert overshoot(1, 0) == 0
    assert overshoot(1, 1) == 1
    for d in range(7):
        for n in range(1, 11):
            overshoot(n, d)
    print("Ordered histories and marked coefficients agree. All masses normalize.")
    print("Scaled overshoot probability and predicted limit")
    for d in (0, 1, 2):
        limit = (2/3)**0.75 * gamma(d+1.25) / (2*fac(d))
        for n in (16, 64, 256):
            p = overshoot(n, d)
            print(f"d={d} n={n:>3} scaled={float(p)*n**0.25:.8f} limit={limit:.8f}")


if __name__ == "__main__":
    main()
