"""Exact arithmetic and simple graph checks for minimum degree peeling."""

from fractions import Fraction as F
from itertools import combinations


def phase(i, q):
    j = q // (i - 1)
    return F(2 * j * (i - 1) - q, j * (j - 1))


def extend(k, q, end):
    """Advance the maximal total degree by whole intervals of constant j."""
    i = k
    while i < end:
        j = q // (i - 1)
        steps = end - i
        if j >= 2:
            gap = (j + 1) * (i - 1) - q
            steps = min(steps, (gap + j - 2) // (j - 1))
        assert steps > 0
        q += 2 * j * steps
        i += steps
    return q


def score(y, h):
    return F(h, h + 1) * (1 - h / (2 * y))


def best(y):
    h = 1
    while h * h + 3 * h + 1 < 2 * y:
        h += 1
    return h


def example(n, k):
    """Return the phase, output value, path radius and certified lower ratio."""
    assert 2 * k <= n <= k * k and k >= 3
    y = F(k * k, n - k)
    h = best(y)
    a = ((h + 1) * (k - 1) + 1) // 2
    q = extend(k, 2 * a, n - k)
    d = min(k - 1, q // (n - k))
    return h, a, d, F(k * d - d * (d + 1) // 2, a)


def add(graph, u, v):
    assert u != v and u not in graph[v]
    graph[u].add(v)
    graph[v].add(u)


def padding(k, a, m):
    graph = [set() for _ in range(k)]
    for u, v in list(combinations(range(k), 2))[:a]:
        add(graph, u, v)
    while True:
        x = min(range(k), key=lambda u: len(graph[u]))
        y = max(range(k), key=lambda u: len(graph[u]))
        if len(graph[y]) <= len(graph[x]) + 1:
            break
        z = min(graph[y] - graph[x] - {x})
        graph[y].remove(z)
        graph[z].remove(y)
        add(graph, x, z)
    q = 2 * a
    for i in range(k, m):
        j = q // (i - 1)
        graph.append(set())
        for u in sorted(range(i), key=lambda x: len(graph[x]))[:j]:
            add(graph, i, u)
        q += 2 * j
        degrees = [len(g) for g in graph]
        assert sum(degrees) == q and min(degrees) == j and max(degrees) <= j + 1
        assert extend(k, 2 * a, i + 1) == q
    return graph


def witness(n, k):
    h, a, d, ratio = example(n, k)
    m = n - k
    graph = padding(k, a, m)
    graph.extend(set() for _ in range(k))
    for v in range(m, n):
        for u in range(max(m, v - d), v):
            add(graph, u, v)
    assert ratio == F(sum(map(len, graph[m:])), 2 * a)
    live = set(range(n))
    for v in (*range(m, n), *reversed(range(k, m))):
        assert len(graph[v] & live) == min(len(graph[u] & live) for u in live)
        live.remove(v)
    assert sum(len(graph[v] & live) for v in live) == 2 * a


def exhaustive(n):
    """Check every tie choice through reachable subsets for each graph."""
    pairs = list(combinations(range(n), 2))
    full = (1 << n) - 1
    verts = [[i for i in range(n) if mask >> i & 1] for mask in range(full + 1)]
    by_size = [[m for m, v in enumerate(verts) if len(v) == k] for k in range(n + 1)]
    worst = [F(1) for _ in range(n + 1)]
    for word in range(1, 1 << len(pairs)):
        row = [0] * n
        for t, (u, v) in enumerate(pairs):
            if word >> t & 1:
                row[u] |= 1 << v
                row[v] |= 1 << u
        q = [sum((row[u] & mask).bit_count() for u in us)
             for mask, us in enumerate(verts)]
        reach = {full}
        for k in range(n, 1, -1):
            opt = max(q[s] for s in by_size[k])
            a = min(q[s] for s in reach)
            assert 0 < a <= opt
            assert q[full] <= extend(k, a, n)
            worst[k] = max(worst[k], F(opt, a))
            prev = set()
            for s in reach:
                deg = {v: (row[v] & s).bit_count() for v in verts[s]}
                d = min(deg.values())
                for v in verts[s]:
                    if deg[v] == d:
                        t = s ^ (1 << v)
                        assert q[s] == q[t] + 2 * d and (k - 2) * d <= q[t]
                        prev.add(t)
            reach = prev
    return worst[2:]


def check():
    for k in range(2, 19):
        for a in range(k * (k - 1) // 2 + 1):
            padding(k, a, 3 * k)
            q = 2 * a
            j = q // (k - 1)
            for i in range(k, 10 * k):
                l = q // (i - 1)
                if j < 2:
                    assert l <= j
                else:
                    b = phase(i, q)
                    a0 = phase(k, 2 * a)
                    assert a0 <= b <= a0 + F(2, j) - F(2, l)
                    assert (l - 1) * a0 <= i - 1 <= l * (a0 + F(2, j))
                q += 2 * l
            assert q == extend(k, 2 * a, 10 * k)
    for n in range(6, 55):
        for k in range(3, n // 2 + 1):
            if n <= k * k:
                witness(n, k)
    for k in range(6, 251):
        n = k * k - 2 * k + 4
        m = n - k
        assert extend(k, 2 * (k - 1), m) == m * (k - 1)
        assert example(n, k)[3] == F(k, 2)
        if k <= 16:
            witness(n, k)
    for h in range(1, 32):
        cutoff = F(h * h + 3 * h + 1, 2)
        for y in (F(1), F(h), cutoff - F(1, 3), cutoff, cutoff + F(1, 3)):
            top = best(y)
            assert top <= y and score(y, top) == max(score(y, i) for i in range(1, 40))
            for a in range(13):
                t = F(a, 12)
                g = h + t
                z = (h + 1) * (h + 2 * t) / g
                f = g * (1 - g / (2 * y)) if g <= y else y / 2
                assert f / z <= score(y, top)
    for n in range(2, 7):
        worst = exhaustive(n)
        expected = [F(1)] * (n - 1)
        if n >= 5:
            expected[1] = F(2)
        if n == 6:
            expected[2] = F(3, 2)
        assert worst == expected
        print("order", n, "worst by k from 2", *worst)
    print("n k h A D witness/greedy profile weighted")
    for a in (4, 8, 16, 32, 64):
        n = a ** 4
        for k in (a * a, a ** 3):
            h, out, d, lower = example(n, k)
            main = 2 * F(n - k, k)
            profile = main * score(F(k * k, n - k), h)
            print(n, k, h, out, d, lower, float(profile), main)


if __name__ == "__main__":
    check()
