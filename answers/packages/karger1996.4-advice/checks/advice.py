"""Finite checks for the reductions. Capacities use exact rational arithmetic."""

from collections import deque
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random


def graph(n):
    return [[Q() for _ in range(n)] for _ in range(n)]


def add(c, i, j, x):
    c[i][j] += x
    c[j][i] += x


def send(f, i, j, x):
    f[i][j] += x
    f[j][i] -= x


def check(c, f, s, t, value):
    for i in range(len(c)):
        assert sum(f[i]) == value*((i == s)-(i == t))
        for j in range(len(c)):
            assert abs(f[i][j]) <= c[i][j]
            assert f[i][j] == -f[j][i]


def reach(c, s, f):
    parent = {s: None}
    queue = deque([s])
    while queue:
        v = queue.popleft()
        for i, cap in enumerate(c[v]):
            if cap > f[v][i] and i not in parent:
                parent[i] = v
                queue.append(i)
    return parent


def maximum(c, s, t):
    f = graph(len(c))
    while True:
        parent = reach(c, s, f)
        if t not in parent:
            return f
        j = t
        path = []
        while j != s:
            path.append((parent[j], j))
            j = parent[j]
        amount = min(c[i][j]-f[i][j] for i, j in path)
        for i, j in path:
            send(f, i, j, amount)


def clean(f):
    """Direct cycle cancellation for tiny instances."""
    n = len(f)

    def backtrack(path):
        i = path[-1]
        for j in range(n):
            if f[i][j] <= 0:
                continue
            if j in path:
                return path[path.index(j):] + [j]
            hit = backtrack(path+[j])
            if hit:
                return hit
        return []

    for i in range(n):
        while cycle := backtrack([i]):
            arcs = list(zip(cycle, cycle[1:]))
            amount = min(f[u][v] for u, v in arcs)
            for u, v in arcs:
                send(f, u, v, -amount)


def cuts(c):
    """Canonicalize shores as masks containing vertex zero."""
    out = {}
    n = len(c)
    for mask in range(1, 2**n-1, 2):
        out[mask] = sum(c[i][j] for i, j in combinations(range(n), 2)
                        if ((mask >> i) ^ (mask >> j)) & 1)
    return out


def mins(tab, s=None, t=None):
    valid = [m for m in tab if s is None or ((m >> s) ^ (m >> t)) & 1]
    v = min(tab[m] for m in valid)
    return v, {m for m in valid if tab[m] == v}


def star(n, i):
    return 1 if i == 0 else 2**n-1-2**i


def boost(c):
    d = 4*(1+sum(map(sum, c))/2)
    h = [(d-sum(row))/2 for row in c]
    z = [row[:] for row in c]
    for i in range(2, len(c)):
        add(z, 0, i, h[i])
        add(z, i, 1, h[i])
    add(z, 0, 1, d)
    return z, d, h


def other(c, d, x, y):
    """Explicit flow from internal vertex x to any distinct y."""
    f = graph(len(c))
    for j in range(len(c)):
        send(f, x, j, c[x][j])
        if j != x and y >= 2:
            send(f, j, y, c[j][y])
    a, b = (1, 0) if y == 1 else (0, 1)
    for j in range(2, len(c)):
        if j not in (x, y):
            send(f, j, a, -sum(f[j]))
    send(f, b, a, -sum(f[b]))
    check(c, f, x, y, d)


def verify(c):
    n = len(c)
    old = cuts(c)
    opt, masks = mins(old, 0, 1)
    if mins(old)[0] > 0:
        path = graph(n+1)
        for i, j in combinations(range(n), 2):
            add(path, i, j, c[i][j])
        add(path, 0, n, Q(1, 3))
        add(path, 1, n, Q(1, 3))
        assert mins(cuts(path)) == (Q(2, 3), {star(n+1, n)})
        check(c, [row[:n] for row in maximum(path, 0, 1)[:n]], 0, 1, opt)

    z, d, h = boost(c)
    new = cuts(z)
    assert mins(new) == (d, {star(n, i) for i in range(2, n)})
    for i, j in combinations(range(n), 2):
        if (i, j) == (0, 1):
            continue
        assert mins(new, i, j) == (d, {star(n, t) for t in (i, j) if t >= 2})
        other(z, d, j, i)
    for m in masks:
        assert new[m] == old[m]+d+sum(h[2:])
    assert mins(new, 0, 1) == (opt+d+sum(h[2:]), masks)
    f = maximum(z, 0, 1)
    send(f, 0, 1, -d)
    for j in range(2, n):
        send(f, 0, j, -h[j])
        send(f, j, 1, -h[j])
    clean(f)
    check(c, f, 0, 1, opt)
    if not mins(old)[0]:
        return

    for k in sorted({1, int(opt), int(opt)+1}):
        demand = Q(2*k-1, 2)
        a = graph(n+2)
        for i, j in combinations(range(n), 2):
            add(a, i+2, j+2, c[i][j])
        add(a, 0, 2, demand)
        add(a, 1, 3, demand)
        z, d, h = boost(a)
        assert all((4*v).denominator == 1 for row in z for v in row)
        got = cuts(z)
        value, sides = mins(got, 0, 1)
        full = d+sum(h[2:])+demand
        assert (value == full) == (opt >= k)
        if k <= opt:
            assert sides == {star(n+2, i) for i in (0, 1)}
            f = maximum(z, 0, 1)
            check(c, [row[2:] for row in f[2:]], 0, 1, demand)
        else:
            assert value < full


def reversed_edge():
    c = graph(5)
    for i, j, v in [(0, 2, 2), (2, 3, 1), (3, 1, 1), (2, 4, 1)]:
        add(c, i, j, v)
    z, d, h = boost(c)
    f = graph(5)
    for i, j in [(0, 2), (2, 3), (3, 1), (0, 2), (2, 4), (4, 0)]:
        send(f, i, j, 1)
    lifted = [row[:] for row in f]
    send(lifted, 0, 1, d)
    for i in range(2, 5):
        send(lifted, 0, i, h[i])
        send(lifted, i, 1, h[i])
    check(z, lifted, 0, 1, mins(cuts(z), 0, 1)[0])
    assert f[4][0] == 1 > c[4][0]
    clean(f)
    check(c, f, 0, 1, 1)


def tied_threshold():
    """Equality with the unshifted threshold can add an internal minimum cut."""
    c = graph(4)
    for i, j in [(0, 2), (2, 3), (3, 1)]:
        add(c, i, j, 1)
    z, d, h = boost(c)
    assert mins(cuts(z), 0, 1) == (d+sum(h[2:])+1, {1, 5, 13})


def main():
    tied_threshold()
    reversed_edge()
    for n in (3, 4):
        for weights in product(range(3), repeat=n*(n-1)//2):
            c = graph(n)
            for (i, j), w in zip(combinations(range(n), 2), weights, strict=True):
                add(c, i, j, w)
            verify(c)
    rng = Random(97)
    for n in (5, 6, 7):
        for _ in range(18):
            c = graph(n)
            for i, j in combinations(range(n), 2):
                add(c, i, j, rng.randrange(8))
            verify(c)
    print("Cut lists, auxiliary flows, projection and threshold checks passed.")


if __name__ == "__main__":
    main()
