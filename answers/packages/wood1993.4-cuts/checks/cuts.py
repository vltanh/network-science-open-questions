"""Exact finite checks of Wood's rows, cut choices and the threshold bound."""
from fractions import Fraction as Q
from itertools import product
from random import Random


def subsets(m):
    return [tuple(i for i in range(m) if mask >> i & 1) for mask in range(1 << m)]


def indicators(a, S, ordered):
    s = min(1, sum(a[i] for i in S))
    t = max(0, 1 - sum(1 - x for i, x in enumerate(a) if i not in S))
    if ordered:
        t = max(s, t)
    return s, t


def model(m, arcs, R, a, b, g, family=None, ordered=False):
    assert all(0 <= q <= 1 for q in (*a, *b, *g))
    p = (*a, 0, 1)
    assert all(p[j] <= p[i] + b[k] + g[k] for k, (i, j, u, r) in enumerate(arcs))
    charge = sum(r * g[k] for k, (_, _, _, r) in enumerate(arcs))
    if family is not None:
        for S in family:
            side = {m, *S}
            fwd = [k for k, (i, j, u, r) in enumerate(arcs) if i in side and j not in side]
            choices = []
            for K in subsets(len(fwd)):
                A = [fwd[k] for k in K]
                bill = sum(arcs[k][3] for k in A)
                if bill <= R:
                    choices.append((sum(arcs[k][2] for k in A), bill, A))
            s, t = indicators(a, S, ordered)
            best = max(choices)[0]
            bills = set()
            for val, bill, A in choices:
                if val == best:
                    bills.add(bill)
                    assert all(t - s <= (g[k] if k in A else b[k]) for k in fwd)
            assert len(bills) == 1
            charge += (R - bills.pop()) * (t - s)
    return charge <= R


def examples():
    for m in range(2, 8):
        arcs = [(m, i, 1, 2) for i in range(m)] + [(i, m + 1, 1, 2) for i in range(m)]
        a = (1, 0) if m == 2 else (Q(1, 2),) * m
        g = (*a, *(1 - x for x in a))
        z = (0,) * (2 * m)
        F = [(0,)] if m == 2 else subsets(m)
        assert model(m, arcs, 3, a, z, g, F)
        assert not model(m, arcs, 3, a, z, g, F, True)
        assert not model(m, arcs, 3, a, z, g)
        if m >= 3:
            b = (Q(1, 2) - Q(3, 4 * m),) * (2 * m)
            assert model(m, arcs, 3, a, b, (Q(3, 4*m),) * (2*m), F, True)
            assert sum(b) == m - Q(3, 2)
    for R in range(1, 25):
        arcs = [(1, 2, 2, 1), (1, 0, 1, R), (0, 2, 1, R)]
        x = Q(1, R)
        assert model(1, arcs, R, (1,), (0,x,0), (1,1-x,0))
        for ordered in (False, True):
            assert model(1, arcs, R, (1,), (0,1,0), (1,0,0), subsets(1), ordered)
            assert model(0, [(0,1,1,R+1)], R, (), (1,), (0,), [()], ordered)
        assert model(0, [(0,1,1,R+1)], R, (), (Q(1,R+1),), (Q(R,R+1),))


def extrema():
    grid = [Q(i, 4) for i in range(5)]
    for m in range(6):
        F = subsets(m)
        peak = 0
        for a in product(grid, repeat=m):
            peak = max(peak, sum(max(0, s - t) for s, t in
                                 (indicators(a, S, False) for S in F)))
        assert peak == (2**m - m - 2 if m >= 3 else int(m == 2))
    for x, y in product(grid, repeat=2):
        for ordered in (False, True):
            options = [(t - s) for s, t in product(grid, repeat=2)
                       if s <= x and t >= 1 - y and (not ordered or s <= t)]
            assert min(options) == max(0 if ordered else -1, 1 - x - y)


def thresholds():
    rng = Random(1993)
    for _ in range(300):
        p = [Q(rng.randrange(9), 8) for _ in range(3)] + [0, 1]
        arcs = [(i, j, rng.randint(1, 8), rng.randint(1, 5))
                for i in range(4) for j in range(5) if i != j and j != 3 and rng.randrange(2)]
        g = [Q(rng.randrange(9), 8) for _ in arcs]
        b = [max(0, p[j] - p[i] - g[k]) for k, (i, j, u, r) in enumerate(arcs)]
        R = max(1, -(-sum(g[k]*a[3] for k,a in enumerate(arcs)) // 1))
        value = sum(b[k]*a[2] for k,a in enumerate(arcs))
        best = sum(a[2] for a in arcs)
        for S in subsets(3):
            side = {3, *S}
            fwd = [(u, r) for i,j,u,r in arcs if i in side and j not in side]
            for A in subsets(len(fwd)):
                if sum(fwd[k][1] for k in A) <= R:
                    best = min(best, sum(u for k,(u,r) in enumerate(fwd) if k not in A))
        assert best <= (R+1)*value


if __name__ == "__main__":
    assert __debug__
    examples()
    extrema()
    thresholds()
    print("Cut rows, knapsack choices, credit extrema and threshold comparisons passed.")
