"""Finite exact checks for coordinate resampling and the extremal chambers."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import cos, isclose, pi


def triangle():
    points = ((0, 0), (-1, 0), (1, 0), (0, 1))

    def update(p, chord):
        out = defaultdict(Q)
        for (u, v), mass in p.items():
            for dx, dy in ((1, 0), (0, 1)):
                if chord:
                    line = [z for z in points if (z[0]-u)*dy == (z[1]-v)*dx]
                    for z in line:
                        out[z] += mass / (2*len(line))
                else:
                    out[u, v] += mass / 4
                    for s in (-1, 1):
                        target = (u+s*dx, v+s*dy)
                        out[target if target in points else (u, v)] += mass / 8
        assert sum(out.values()) == 1
        return out

    def distance(p):
        return sum(abs(p[z]-Q(1, 4)) for z in points) / 2

    for scale in (Q(1), Q(1, 3)):
        a = f = {z: (1-scale)/4 + scale*(z == (0, 0)) for z in points}
        for t in range(1, 6):
            a, f = update(a, False), update(f, True)
            assert distance(a) == scale*Q(3, 4*2**t)
        assert distance(f) == scale*Q(7, 216) > distance(a)


def paths():
    # Floating point probes only for the trigonometric eigenvectors.
    for m in range(2, 33):
        for j in range(1, m):
            x = [cos((i+0.5)*j*pi/m) for i in range(m)]
            assert abs(sum(x)) < 1e-11
            a = sum((s-t)**2 for s, t in zip(x, x[1:]))
            f = 4*sum(s*s for s in x)
            assert isclose(a/f, (1-cos(j*pi/m))/2, abs_tol=1e-13)


def graph(m, k):
    coords, group, intended = [], [], set()

    def point(x, bits, p):
        coords.append((x, frozenset(bits)))
        group.append(p)
        return len(coords)-1

    def join(i, j):
        intended.add(tuple(sorted((i, j))))

    for x in range(m):
        point(x, [], x % 2)
        if x:
            join(x-1, x)
    for p in range(2):
        for r in range(k):
            b, c = (p, r, -1), (p, r, -2)
            rail = [point(x, [b, c], p) for x in range(m)]
            for i, j in zip(rail, rail[1:]):
                join(i, j)
            for x in range(p, m, 2):
                t = (p, r, x)
                path = [x, point(x, [t], p), point(x, [t, b], p),
                        point(x, [t, b, c], p), rail[x]]
                for i, j in zip(path, path[1:]):
                    join(i, j)

    w = m//2 + k*(5*m//2)
    d = 1 + 2*k*(2+m//2)
    assert len(set(coords)) == len(coords) == 2*w
    assert group.count(0) == w
    layers = defaultdict(list)
    for x, bits in coords:
        layers[bits].append(x)
    assert all(sorted(xs) == list(range(min(xs), max(xs)+1)) for xs in layers.values())
    edges, toggled = set(), set()
    degree = [0]*len(coords)
    for i, j in combinations(range(len(coords)), 2):
        (x, a), (y, b) = coords[i], coords[j]
        if abs(x-y)+len(a ^ b) != 1:
            continue
        edges.add((i, j))
        toggled.update(a ^ b)
        degree[i] += 1
        degree[j] += 1
        assert group[i] == group[j] or j < m
    assert len(toggled) == d-1
    assert edges == intended and max(degree) <= d
    return group, edges


def positive(a):
    # Fraction-free elimination. Pivots are leading principal minors.
    old = 1
    for k, row in enumerate(a):
        pivot = row[k]
        assert pivot > 0
        for i in range(k+1, len(a)):
            for j in range(k+1, len(a)):
                val, rem = divmod(a[i][j]*pivot - a[i][k]*row[j], old)
                assert rem == 0
                a[i][j] = val
        old = pivot


def bound(m):
    group, edges = graph(m, 1)
    n = len(group)
    c = 3*m*(m+7)
    k = 4*m*(m+1)*c
    w = m//2+k*(5*m//2)
    assert 2*m*(m-1)*(m+1)*c <= w
    factor = (m+1)*(m+2)+m

    # Use equal values on corresponding copies, then zero-sum copy deviations.
    for common in (True, False):
        weight = [1 if i < m or not common else k for i in range(n)]
        start = 1 if common else m
        mat = [[0]*n for _ in range(n)]
        for i, j in edges:
            e = 2*w*w*factor*weight[j]
            mat[i][i] += e
            mat[j][j] += e
            mat[i][j] -= e
            mat[j][i] -= e
        for i in range(n):
            for j in range(n):
                v = 2*w*weight[i]*(i == j)
                if common:
                    v -= weight[i]*weight[j]
                mat[i][j] -= 2*m*m*(m-1)*v
        positive([row[start:] for row in mat[start:]])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    paths()
    triangle()
    for length in range(2, 13, 2):
        graph(length, 3)
        bound(length)
    print("Path modes, triangle distances, chamber incidences and variance checks passed.")
