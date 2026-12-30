"""Finite checks for the Gaussian sampling estimates and the order recursion."""
from fractions import Fraction as F
from itertools import combinations, product
from math import exp, log, log1p, erfc, sqrt


def test_survival():
    for q in (3, 4, 7, 23, 91):
        r = F(1, q - 1)
        assert r / (1 - r) == F(1, q - 2)
        assert 1 - r * r >= F(3, 4)
        for t in map(F, (0, 1, 2, 5, 18)):
            for dx, dy in product((F(0), F(1, 11), F(6)), repeat=2):
                x, y = t + dx, t + dy
                numerator = r*r*(x*x + y*y) + 2*r*x*y
                assert numerator >= 2*t*t*r*(1+r)
            # Numerical check at and beyond the cutoff t=0.
            p = erfc(t / sqrt(2)) / 2
            assert exp(-t*t/2) / (16*(1+t)) < p < exp(-t*t/2)


def test_sampling():
    # All simple graphs on five vertices. For each sample size find
    # the minimum induced ordered edge count. Test the extreme laws
    # on those sizes with mean 2M, including point masses.
    n = 5
    pairs = list(combinations(range(n), 2))
    sizes = [s.bit_count() for s in range(1 << n)]
    for g in range(1 << len(pairs)):
        lowest = [n*n] * (n+1)
        for s, k in enumerate(sizes):
            edge = sum(2 for j, (u, v) in enumerate(pairs)
                       if g >> j & 1 and s >> u & 1 and s >> v & 1)
            lowest[k] = min(lowest[k], edge)
        for M in (1, 2):
            d = min(F(2 * lowest[k], k*k) for k in range(M, n+1))
            assert lowest[2*M] >= d * M*M
            for i in range(2*M):
                for j in range(2*M+1, n+1):
                    p = F(j-2*M, j-i)
                    assert p*i + (1-p)*j == 2*M
                    assert p*lowest[i] + (1-p)*lowest[j] >= d*M*M


def test_recurrence():
    # Extremal increments H(q-1)-H(q)=2/(q-1), both order branches.
    for Q in (2, 3, 8, 36, 225):
        for terminal in (F(0), F(11, 13), F(100000)):
            H = {Q: terminal}
            for q in reversed(range(3, Q+1)):
                H[q-1] = H[q] + F(2, q-1)
            order = H[2] + 10
            for q in range(3, Q+1):
                order = max(H[q] + 6*q, (q-2)*order/q + H[q]+28)
                assert 3*order <= (q+1)*(H[q]+30)
    for q in range(3, 300):
        for t in (F(0), F(7, 3), F(10**6)):
            assert 30*q*(2*t+9) < 4*q*4096*(1+t)


def test_application():
    # Numerical checks of the rounded threshold at both endpoints.
    from math import ceil
    for L in (10**4, 10**6, 10**10):
        for y in (0, log(L), sqrt(L)-log(L)):
            W = y + 2*log1p(y) + 64
            q = ceil(3*L / W)
            t = y + log(L/q)
            H = t + log1p(t)
            assert 2 <= q <= L
            assert H + 30 <= W - 20
            assert (q+1)*(H+30) <= 3*(L-log(L))


if __name__ == "__main__":
    for check in (test_survival, test_sampling, test_recurrence, test_application):
        check()
        print(check.__name__, "passed")
