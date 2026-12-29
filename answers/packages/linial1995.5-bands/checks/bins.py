"""Exact checks of the finite differences, private choices and bin paths."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from random import Random


def windows():
    for m in range(1, 12):
        for u, s, z in product(range(2*m+2), range(m+3), range(4)):
            def hit(i, j):
                return int(z+i+j == u) - int(z+i+j == u+s)

            v = sum(abs(sum(hit(i, j) for j in range(m))) for i in range(m))
            assert v <= 2 * min(m, s)
            assert v**3 <= 8*m*s**2
            for j in range(1, 5):
                y = 2**j
                eps = Q(1, m*y**9)
                assert v**3 <= (2*m*m*eps*y**15)**3 * (eps*s)**2


def dist(x, y):
    return max(abs(a-b) for a, b in zip(x, y))


def choices(points, depth):
    # Distances are in units of the original separation.
    unit = 256**depth
    tents = {}
    widths = {}
    for j in range(1, depth+2):
        r = Q(unit, 256**j)
        net = []
        for x in points:
            if all(4*dist(x, c) >= r for c in net):
                net.append(x)
        for c in net:
            tents[j, c] = {x: min(1, max(0, 2-4*dist(x, c)/r)) for x in points}
            widths[j, c] = max(1, unit // 2**(9*j))
        assert all(any(tents[j, c][x] == 1 for c in net) for x in points)
    return tents, widths


def private(depth, tents, widths, seq):
    idx = range(len(seq))
    nearest = [min((k for k in idx if i != k), key=lambda k: dist(seq[i], seq[k]))
               for i in idx]
    order = list(idx)
    if sum(k < i for i, k in enumerate(nearest)) < 3:
        order.reverse()
    marks = [i for pos, i in enumerate(order) if nearest[i] in order[:pos]][:3]
    assert len(marks) == 3
    previous, used = [], set()
    unit = 256**depth
    for i in order:
        x = seq[i]
        delta = min([unit] + [dist(x, p) for p in previous])
        j = next((j for j in range(1, depth+2) if 256**j * delta > unit), depth+1)
        if delta:
            key = next(k for k in tents if k[0] == j and tents[k][x] == 1)
            assert key not in used
            used.add(key)
            assert widths[key]*2**(9*j) >= unit
            assert all(tents[key][y] == 0 for y in previous)
            if i in marks:
                assert all(tents[key][seq[k]] == 0 for k in idx if k != i)
        else:
            assert 2**(45*j) >= unit**5
        previous.append(x)


def paths(bins, depth):
    load = Counter(bins)
    assert load[0] == 0
    for k in load:
        child = k
        total = 0
        for j in range(depth, -1, -1):
            scale = 256**(depth-j)
            parent = child // (256*scale) * (256*scale) if j else 0
            assert child % scale == 0 and (not j or child-parent < 256*scale)
            total += load[child] - load[parent]
            child = parent
        assert total == load[k]
    rank = sorted(range(len(bins)), key=lambda i: (bins[i], i))
    for i, x in enumerate(rank):
        for k, y in enumerate(rank[i:]):
            assert k <= (1+bins[y]-bins[x]) * max(load.values())


def moments():
    # An earlier coefficient can affect later scores through a fractional tent.
    outcomes = list(product(range(3), repeat=4))
    scores = [(1+a+b, 1+(a+b)//2+c+d) for a, b, c, d in outcomes]
    for u, v in product(range(9), repeat=2):
        rows = [tuple(int(t == u)-int(t == v) for t in row) for row in scores]
        lhs = sum(sum(row)**6 for row in rows)
        rhs = 0
        for x in product(range(2), repeat=6):
            k = sum(x)
            rhs += sum(left**(6-k)*right**k for left, right in rows)
        assert lhs == rhs


def geometry():
    rng = Random(841995)
    points = [(0, 0), (1, 0), (64, 1), (83, 0), (256, 1), (65537, 0)]
    for depth in range(4):
        tents, widths = choices(points, depth)
        for seq in product(points[:3], repeat=6):
            private(depth, tents, widths, seq)
        for _ in range(100):
            private(depth, tents, widths, rng.choices(points, k=6))
            coeff = {k: rng.randrange(m)+rng.randrange(m) for k, m in widths.items()}
            bins = [1+int(sum(t[x]*coeff[k] for k, t in tents.items())) for x in points]
            paths(bins, depth)
            for i, x in enumerate(points):
                for l, y in enumerate(points):
                    assert abs(bins[l]-bins[i]) <= 1 + 16*81*dist(x, y)
    line = [-5, -4, 0, 1, 100]
    assert all(j-i <= y-x for i, x in enumerate(line)
               for j, y in enumerate(line) if i <= j)


if __name__ == "__main__":
    windows()
    moments()
    geometry()
    print("Window, moment, geometry and ordering checks passed.")
