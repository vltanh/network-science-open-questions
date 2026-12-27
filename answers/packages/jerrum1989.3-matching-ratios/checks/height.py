"""Exact matching tests for the height estimates and the sharpness examples."""

from functools import cache
from itertools import combinations, pairwise
from random import Random


class Matchings:
    def __init__(self, n, edges):
        self.n = n
        self.all = (1 << n) - 1
        self.edge = {}
        self.row = [{} for _ in range(n)]
        for i, j, w in edges:
            assert i != j and w >= 1 and j not in self.row[i]
            self.row[i][j] = self.row[j][i] = w
            self.edge[min(i, j), max(i, j)] = w

        @cache
        def count(mask):
            if not mask:
                return 1
            # Prefer a forced edge. The weights multiply along a matching.
            active = [x for x in range(n) if (mask >> x) & 1]
            i = min(active, key=lambda x: sum(mask >> j & 1 for j in self.row[x]))
            return sum(w * count(mask ^ (1 << i) ^ (1 << j))
                       for j, w in self.row[i].items() if mask >> j & 1)

        self.count = count
        self.z = count(self.all)

    def q(self, *holes):
        if len(set(holes)) != len(holes):
            return 0
        return self.count(self.all ^ sum(1 << x for x in holes))

    def check(self, black=None):
        if not self.z:
            return
        n, z = self.n, self.z
        vertices = range(n)
        edges = list(self.edge)
        k = max(self.edge.values())
        c = [[self.q(i, j) for i in vertices] for j in vertices]
        h = list(map(max, c))
        m = max(h)
        assert min(h) * len(edges) * k >= z
        base = 1 + len(edges) * (3 * k ** 2 * n ** 10 + 2 * k)
        if base * z < m:
            q = len(set(h))
            assert m <= z * pow(base, min(q * 2 ** (q - 1), m.bit_length()))
        w = sum(self.edge.values())
        sharp = 1 + 6 * n ** 2 * (2 * w + 2) ** 2 + 2 * w
        if sharp * z < m:
            q = len(set(h))
            assert m <= z * pow(sharp, min(q * 2 ** (q - 1), m.bit_length()))
        if black is not None:
            vals = sorted({h[i] for i in black})
            assert vals[0] <= 2 * z
            vol = {t: sum(sum(self.row[i].values()) for i in black if h[i] == t)
                   for t in vals}
            assert sum(vol.values()) == w
            bound = 2 * z
            for t in vals:
                assert t <= max(2 * z, sum(4 * r * vol[r] for r in vals if r < t))
                assert t <= bound
                bound *= 1 + 4 * vol[t]
            for left, right in pairwise(vals):
                assert right <= max(2 * z, 4 * len(edges) * k * left)
        for s in combinations(vertices, 3):
            r = max(self.q(*(x for x in s if x != i)) * h[i] for i in s)
            for i, j in edges:
                d = abs(self.q(*s, i) * h[j] - self.q(*s, j) * h[i])
                assert d <= 6 * r
        # The accounting identity holds at every integer score with maximal
        # values on the two holes, including tied maximum heights.
        u = h.index(m)
        v = c[u].index(m)
        delta = {(i, j): (m * c[i][j] - z * self.q(u, v, i, j)) * w
                 for (i, j), w in self.edge.items()}
        assert sum(delta.values()) == m * z
        for r0 in (1, 3, 11):
            f = [x * r0 // m for x in h]
            assert sum(d * (f[i] + f[j] - r0) for (i, j), d in delta.items()) == r0 * m * z
        self.check_gaps(c, h, delta, m, k)

    def check_gaps(self, c, h, delta, m, k):
        z, n = self.z, self.n
        products = {(i, j): h[i] * h[j] for i, j in self.edge}
        for a in sorted(set(products.values())):
            big = [e for e, t in products.items() if t >= a]
            small = [e for e, t in products.items() if t < a]
            t = max([m * z] + [products[e] for e in small])
            if a < t:
                continue
            assert sum(delta[e] for e in big) * a <= len(self.edge) * 3 * k ** 2 * n ** 10 * m * t * z
            budget = 2 * sum(self.edge[e] for e in small) + 2
            assert sum(delta[e] for e in big) * a <= 6 * n * n * budget ** 2 * m * t * z
            for i, j in small:
                assert -delta[i, j] <= 2 * self.edge[i, j] * h[i] * h[j]
            for x in range(n):
                reached = {x}
                for _ in range(n):
                    for i, j in big:
                        if i in reached or j in reached:
                            reached.update((i, j))
                for y in reached:
                    assert c[x][y] * a <= 2 * (n - 1) * h[x] * h[y] * z


def layers(s, q, k):
    """Cycles with complete forward links, black vertices first within each layer."""
    w = 2 * s
    edges = []
    for a in range(q):
        t = w * a
        for j in range(s):
            edges += [(t + j, t + s + j, 1), (t + j, t + s + (j + 1) % s, 1)]
            if a + 1 < q:
                edges += [(t + j, t + w + s + i, k) for i in range(s)]
    g = Matchings(w * q, edges)
    assert g.z == 2 ** q
    for i in range(q):
        for j in range(q):
            n = 0 if i < j else 2 ** (q - i + j - 1) * (s * s * k) ** (i - j)
            for x in range(s):
                for y in range(s):
                    assert g.q(i * w + x, j * w + s + y) == n
    if w * q <= 14:
        g.check(black=[x for x in range(w * q) if x % w < s])


def root_cycle(s):
    if s == 0:
        return 2, [(0, 1, 1)]
    edges = [(0, 2, 1), (1, 3, 1)]
    for i in range(2 * s):
        edges += [(2 + i % 2, 4 + i, 1), (4 + i, 4 + (i + 1) % (2 * s), 1)]
    return 4 + 2 * s, edges


def amplify(n, edges, w):
    out = [(0, 2, 1), (1, 3, 1), (4, 5, 1)]
    for i in (0, 1):
        t = 6 + i * n
        out.extend((t + u, t + v, k) for u, v, k in edges)
        out.extend((t + u, v + i, w) for u in (0, 1) for v in (2, 4))
    return 2 * n + 6, out


def cap(n, edges):
    """Replace the leaf on each side by the subdivision vertex of a K4."""
    out = list(edges)
    for i in (0, 1):
        t = n + 4 * i
        out.extend((t + u, t + v, 1) for u, v in combinations(range(4), 2) if (u, v) != (0, 1))
        out.extend([(i, t, 1), (i, t + 1, 1)])
    return n + 8, out


def recursion():
    for s in (0, 2, 3, 5):
        for w in (1, 3):
            n, edges = root_cycle(s)
            z, a = (1, 1) if not s else (2, s * s)
            for depth in range(4):
                g = Matchings(n, edges)
                assert (g.z, g.q(0, 1)) == (z, a)
                if not s:
                    c = Matchings(*cap(n, edges))
                    assert {len(row) for row in c.row} == {3}
                    assert (c.z, c.q(0, 1)) == (4 * z, 4 * a)
                if n <= 14:
                    g.check()
                n, edges = amplify(n, edges, w)
                z, a = z * z, 4 * w ** 4 * a * a


def odd_roots():
    """The tips of the odd graph are the vertices in its bottom cycles."""
    for s in (2, 3, 5):
        for k in (1, 4):
            n = 2 * s + 1
            h = list(range(2 * s))
            edges = [(i, (i + 1) % len(h), 1) for i in h]
            edges += [(n - 1, i, k) for i in h]
            a, b = 2, 2 * k * s * s
            for level in range(3 if s == 2 else 2):
                g = Matchings(n, edges)
                assert g.q(n - 1) == a
                assert sum(g.q(i) for i in h) == b
                assert b >= a * (2 * k * k * s ** 2) ** (2 ** level) // (2 * k)
                joined = edges + [(n + i, n + j, w) for i, j, w in edges]
                joined.append((n - 1, 2 * n - 1, 1))
                graph = Matchings(2 * n, joined)
                assert graph.z == a ** 2
                assert graph.q(0, n) == g.q(0) ** 2
                assert len(h) ** 2 * graph.q(0, n) == b ** 2
                if n < 7:
                    graph.check()
                if level == (2 if s == 2 else 1):
                    break
                h += [n + i for i in h]
                edges = joined + [(2 * n, i, k) for i in h]
                n = 2 * n + 1
                nxt = Matchings(n, edges)
                c = sum(nxt.q(i) for i in h)
                assert c >= 2 * k * b ** 2
                a, b = a ** 2, c


def tests():
    rng = Random(198903)
    for n in (2, 4, 6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            g = Matchings(n, [(x, y, 1) for i, (x, y) in enumerate(pairs) if mask >> i & 1])
            g.check()
    print("Simple graphs and the exchange inequalities passed.", flush=True)
    for n in (6, 8, 10, 12):
        for _ in range(60):
            edges = [(i, j, rng.choice([1, 2, 7, 64, 729]))
                     for i, j in combinations(range(n), 2) if rng.randrange(3) == 0 or
                     (i % 2 == 0 and j == i + 1)]
            Matchings(n, edges).check()
    print("Weighted graphs and the layer accounting passed.", flush=True)
    for q in (1, 2, 3, 4):
        for s in (2, 3, 4):
            for k in (1, 5):
                layers(s, q, k)
    print("The cycle layers passed.", flush=True)
    recursion()
    odd_roots()
    print("Terminal products and the cubic caps passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    tests()
