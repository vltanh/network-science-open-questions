"""Exact checks for grid layouts, jumps and translated contrasts."""

from collections import defaultdict, deque
from fractions import Fraction
from itertools import product


def drawing(p):
    n = 2**p
    vertices = set()
    edges = []

    def add(point):
        assert point not in vertices
        vertices.add(point)
        return point

    def tree(x, y, w, h):
        v = add((x + w // 2, y + h // 2))
        if w == h == 8:
            edges.append((v, (v[0] + 1, v[1])))
        elif w == h:
            for u in (x, x + w // 2):
                edges.append((v, tree(u, y, w // 2, h)))
        else:
            assert h == 2*w
            for u in (y, y + h // 2):
                edges.append((v, tree(x, u, w, h // 2)))
        return v

    root = tree(0, 0, 8*n, 8*n)
    grid = set()
    for i, j in product(range(n), repeat=2):
        x, y = 8*i + 5, 8*j + 5
        v = add((x, y))
        grid.add(v)
        port = add((x, y - 1))
        edges.append((v, port))
        if i:
            edges.append((v, (x - 8, y)))
        if j:
            edges.append((port, (x, y - 8)))

    tracks = set()
    graph = defaultdict(set)
    for a, b in edges:
        assert a in vertices and b in vertices
        assert (a[0] == b[0]) != (a[1] == b[1])
        graph[a].add(b)
        graph[b].add(a)
        x, y = min(a, b)
        dx, dy = int(a[1] == b[1]), int(a[0] == b[0])
        while (x, y) != max(a, b):
            key = x, y, dx, dy
            assert key not in tracks
            tracks.add(key)
            x += dx
            y += dy
            assert (x, y) not in vertices or (x, y) == max(a, b)
    assert len(vertices) == 4*n*n - 1
    assert max(map(len, graph.values())) <= 4
    assert all(0 <= t < 8*n for v in vertices for t in v)
    dist = {root: 0}
    queue = deque([root])
    while queue:
        v = queue.popleft()
        for w in graph[v]:
            if w not in dist:
                dist[w] = dist[v] + 1
                queue.append(w)
    assert dist.keys() == vertices
    assert all(dist[v] == 2*p + 2 for v in grid)


def passages():
    for middle in product((0, 1, 2, 3, 4, 6, 8), repeat=5):
        d = (0, *middle, 8)
        t = [next(i for i, x in enumerate(d) if x >= s) for s in (1, 2, 4, 8)]
        for k, s in enumerate((1, 2, 4)):
            lo, hi = t[k] - 1, t[k+1]
            assert 0 <= lo < hi
            assert max(d[:hi]) < 2*s
            assert (hi-lo) * max(d[i+1] - d[i] for i in range(lo, hi)) >= s


def profiles():
    n = 8
    points = tuple(product(range(n), repeat=2))
    g = {(i, j): (i*j + 5*i - 3*j) % 11 for i, j in points}

    def move(z, v, r=1):
        return tuple((a+r*b) % n for a, b in zip(z, v))

    def energy(u):
        return sum(value**2 for value in u.values())

    for direction in (None, (1, 0), (0, 1), (1, 1), (1, -1)):
        def samples(h):
            if direction:
                return {x: Fraction(g[move(x, direction, h)] - g[x], 10*h)
                        for x in points}
            return {x: Fraction(sum(g[move(x, t)] < 6
                                    for t in product(range(h), repeat=2)), h*h)
                    for x in points}

        u = samples(1)
        first = energy(u)
        assert first <= n*n
        total = 0
        for h in (1, 2, 4, 8):
            v = samples(2*h)
            offsets = ((0, 0), (0, 0), direction, direction) if direction else (
                (0, 0), (0, 1), (1, 0), (1, 1))
            for z in points:
                x = move(z, (3, -5), h)
                children = [u[move(x, t, h)] for t in offsets]
                assert sum(children) == 4*v[x]
                contrast = sum((a-v[x])**2 for a in children)
                if direction:
                    defect = (2*g[move(x, direction, h)] - g[x]
                              - g[move(x, direction, 2*h)])
                    assert (10*h)**2 * contrast == defect**2
                total += contrast
            u = v
        assert total == 4*(first - energy(u))


def constants():
    for k, d in product((4, 8, 1024), (1, 17, 34, 1753)):
        m = 1 << (2**14 * k**4 * d - 1).bit_length()
        for s in (m, 2*m, 1024*m):
            h = 16*k*s // m
            r = Fraction(s, d)
            u = r / (16*k)
            assert 4*k*h <= u / (16*k)
            assert k*(2*u + 2*h) <= 3*k*u
            assert 5*k*u < r/2


if __name__ == "__main__":
    for exponent in range(7):
        drawing(exponent)
    passages()
    profiles()
    constants()
    print("Drawing, first passages, torus profiles and barrier constants passed.")
