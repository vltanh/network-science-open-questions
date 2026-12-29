"""Finite checks for the stopping and hidden-side calculations."""

from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random


def eye(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def apply(a, b):
    return [[sum(u * v for u, v in zip(row, col)) for col in zip(*b)]
            for row in a]


def linear(a, b, x, y):
    return [[x*u + y*v for u, v in zip(row, col)] for row, col in zip(a, b)]


def solve(a, b):
    rows = [r + [v] for r, v in zip(a, b)]
    for i in range(len(rows)):
        div = rows[i][i]
        rows[i] = [v/div for v in rows[i]]
        for j in range(len(rows)):
            if j != i:
                c = rows[j][i]
                rows[j] = [x-c*y for x, y in zip(rows[j], rows[i])]
    return [r[-1] for r in rows]


def stopping(p, pi, horizon):
    n = len(p)
    assert apply([pi], p) == [pi]
    a = u = eye(n)
    for _ in range(1, horizon):
        u = apply(u, p)
        a = linear(a, u, 1, 1)
    a = linear(a, a, F(1, horizon), 0)
    delta = F(1, 16)
    alpha = 1 - delta/2
    q = a
    for _ in range(50):
        if all(abs(v/w - 1) <= delta/8 for row in q for v, w in zip(row, pi)):
            break
        q = apply(q, a)
    stop = []
    for row in q:
        rare = [((alpha*w/v) - (1-delta))/delta for v, w in zip(row, pi)]
        assert all(F(1, 4) <= b <= F(3, 4) for b in rare)
        stop.append([v*(1-delta+delta*b) for v, b in zip(row, rare)])
    reject = linear(q, stop, 1, -1)
    total = stop
    for t in range(1, 8):
        assert total == [[(1-(1-alpha)**t)*v for v in pi] for _ in range(n)]
        total = linear(stop, apply(reject, total), 1, 1)


def channel():
    # Estimate one unknown grid coordinate by binomial rounding.
    for d in (2, 3, 4):
        n = 8*d*d
        m = []
        for i in range(d+1):
            p = F(i, d)
            row = [F(0)]*(d+1)
            for h in range(n+1):
                rounded = (2*d*h + n)//(2*n)
                row[rounded] += comb(n, h) * p**h * (1-p)**(n-h)
            assert row[i] >= F(7, 8) and sum(row) == 1
            m.append(row)
        k = linear(m, eye(d+1), 8, -7)
        assert all(min(r) >= 0 and sum(r) == 1 for r in k)
        for f in product((F(1, 4), F(3, 4)), repeat=d+1):
            c = [(x-F(1, 2))*F(4, 3) for x in f]
            g = solve(linear(eye(d+1), k, 1, F(1, 7)), [F(6, 7)*x for x in c])
            assert all(abs(x) <= F(1, 2) for x in g)
            assert apply(m, [[x+F(1, 2)] for x in g]) == [[x] for x in f]


def bias():
    # Enumerate sign transitions using integer counts of paths ending at each edge color.
    for d in (2, 3, 7, 8, 9, 12, 60):
        a, b = d-1, -1
        prev, cur = 1, F(d-2, d)
        for j in range(1, 60):
            assert F(a+b, d*(d-1)**(j-1)) == cur
            if d >= 8:
                assert cur >= (1-F(4, d))**j
            a, b = (d-2)*a+(d-1)*b, -a
            prev, cur = cur, ((d-2)*cur - prev)/(d-1)


def lifted_walk():
    d, m = 8, 3
    rng = Random(47)
    n = 2*d*m
    adj = [set() for _ in range(n)]
    for i in range(2*d):
        for j in range(i+1, 2*d):
            if i//d == j//d or j == i+d:
                for k, t in enumerate(rng.sample(range(m), m)):
                    u, v = i*m+k, j*m+t
                    adj[u].add(v)
                    adj[v].add(u)
    sign = [1]*(d*m) + [-1]*(d*m)
    assert all(len(a) == d and i not in a for i, a in enumerate(adj))
    assert all(sum(sign[j] for j in a) == (d-2)*sign[i] for i, a in enumerate(adj))
    for i in range(n):
        p = [int(i == j) for j in range(n)]
        for _ in range(4*d):
            p = [d*p[j]+sum(p[k] for k in a) for j, a in enumerate(adj)]
        assert 2*n*min(p) >= (2*d)**(4*d)


if __name__ == "__main__":
    stopping([[F(0), F(1)], [F(1), F(0)]], [F(1, 2)]*2, 5)
    stopping([[F(2, 3), F(1, 3)], [F(1), F(0)]], [F(3, 4), F(1, 4)], 4)
    stopping([[F(1)]], [F(1)], 1)
    channel()
    bias()
    lifted_walk()
    print("Exact stopping checks passed.")
