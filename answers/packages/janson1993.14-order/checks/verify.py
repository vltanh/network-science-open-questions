"""Exact checks of top-line probabilities, transforms and finite bounds."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial


@cache
def survive(state):
    """Components carry their number of vertices and cycle rank capped at two."""
    if sum(rank == 2 for _, rank in state) > 1:
        return Q(0)
    if len(state) == 1:
        return Q(1)
    moves = Counter()
    for i, (size, rank) in enumerate(state):
        others = state[:i]+state[i+1:]
        if rank < 2:
            moves[tuple(sorted(others+((size, rank+1),)))] += size**2
        for j, (m, s) in enumerate(state[:i]):
            rest = others[:j]+others[j+1:]
            merged = (size+m, min(2, rank+s))
            moves[tuple(sorted(rest+(merged,)))] += 2*size*m
    return sum(w*survive(t) for t, w in moves.items()) / sum(moves.values())


def total(r, n):
    m = r+n
    return Q(n**(2*m), 2**m*factorial(m)*factorial(n))


@cache
def allocations(n, t):
    """Words of length t in which every label occurs at least three times."""
    if not n:
        return int(t == 0)
    return sum(comb(t, j)*allocations(n-1, t-j) for j in range(3, t-3*(n-1)+1))


def half(k, row):
    odd = k % 2
    ans = {}
    for i in range(1, k+2):
        ans[i] = i*row.get(i, 0) + Q(k+2*i-1+odd, 2)*row.get(i-1, 0)
        if odd:
            ans[i] /= k+1+2*i
    return ans


def normalized(k, row):
    return {i: w*factorial(i)**2*factorial(k-i)/factorial(2*k+i+2*(k % 2))
            for i, w in row.items()}


def check(rmax, nmax):
    p = {n: survive(((1, 0),)*n) for n in range(1, nmax+1)}
    assert p[1] == 1 and p[2] == Q(139, 144) and p[3] == Q(554171, 583200)
    assert all(p[n] > p[n+1] for n in range(1, nmax))
    e = h = {0: Q(1)}
    prev = {}
    for r in range(1, rmax+1):
        old = e
        e, h0, h, g = {}, h, {}, {}
        k = 2*r
        for v in old:
            m = r-1+v
            weights = (4*v*v, 2*(v*(2*m+3)+(v+1)*(2*m+1)), (2*m+1)*(2*m+5))
            for j, c in enumerate(weights):
                if c == 0:
                    continue
                i = v+j
                den = 8*(r+i)
                lost = (0, 2, 5)[j] if r > 1 else 0
                e[i] = e.get(i, 0)+c*old[v]/den
                h[i] = h.get(i, 0)+(c-lost)*h0[v]/den
                g[i] = g.get(i, 0)+lost*old[v]/den
        mid = half(k-2, old)
        assert half(k-1, mid) == e
        for level, data in ((k-1, mid), (k, e)):
            a = normalized(level, data)
            assert all(a[i]**2 > a[i-1]*a[i+1] for i in range(2, level))
        if r >= 2:
            assert all(g[i]*e[i+1] < g[i+1]*e[i] for i in range(1, k))
            assert all(h[i]*e[i+1] > h[i+1]*e[i] for i in range(1, k))
        for i in range(2, k+1):
            t = e[i-1]/e[i]*Q(2*(k-i+1)*(2*k+i), 3*i*i)
            assert 0 < t < 1
            if k-i > 5*(i-2):
                assert t <= Q(2, 3)
        s = range(1, min(k, nmax)+1)
        E = {i: e[i]/total(r, i) for i in s}
        H = {i: h[i]/total(r, i) for i in s}
        for i in s:
            assert E[i] == Q(allocations(i, 2*(r+i)), i**(2*(r+i)))
            assert H[i] <= p[i] <= H[i]+1-E[i]
            for j in s:
                if i < j and r >= 2:
                    delta = H[i]*E[j]-H[j]*E[i]
                    assert prev.get((i, j), 0) < delta < p[i]-p[j]
                    assert p[i]-p[j]-delta <= 2-E[i]-E[j]
                    prev[i, j] = delta
        if r == 2:
            assert prev[1, 2] == Q(3, 128)
    print("Exact component recursion, endpoint allocations and strict bounds passed.")


if __name__ == "__main__":
    check(48, 13)
