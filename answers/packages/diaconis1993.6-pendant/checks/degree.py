"""Exact checks of the discrete weighted exclusion inequalities with Python 3."""

from fractions import Fraction as Q
from itertools import combinations
from math import comb, isqrt, prod


def operators(d, edges, r):
    """Degree masses and unnormalized Dirichlet matrix from particle proposals."""
    states = [frozenset(x) for x in combinations(range(len(d)), r)]
    index = {a: i for i, a in enumerate(states)}
    w = [sum(d[i] for i in a) for a in states]
    L = []
    for i, a in enumerate(states):
        row = [0] * len(states)
        for x, y in edges:
            if (x in a) != (y in a):
                row[i] += 1
                row[index[a ^ {x, y}]] -= 1
        assert 0 <= row[i] <= w[i] and sum(row) == 0
        L.append(row)
    assert L == list(map(list, zip(*L)))
    return L, w, states


def above(op, x):
    """Test gap > x by anchoring the last value at zero and testing definiteness."""
    L, w, _ = op
    total = sum(w)
    n = len(w) - 1
    a = [[x.denominator * total * L[i][j] - x.numerator *
          (int(i == j) * total - w[j]) * w[i] for j in range(n)] for i in range(n)]
    # Fraction-free elimination. Pivots are the successive leading minors.
    last = 1
    for k in range(n):
        pivot = a[k][k]
        if pivot <= 0:
            return False
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                q, rem = divmod(pivot * a[i][j] - a[i][k] * a[k][j], last)
                assert rem == 0
                a[i][j] = q
        last = pivot
    return True


def bracket(op):
    low, high = Q(0), Q(2)
    for _ in range(22):
        mid = (low + high) / 2
        if above(op, mid):
            low = mid
        else:
            high = mid
    return low, high


def root_floor(x):
    scale = 10**6
    return Q(isqrt(int(x * scale**2)), scale)


def test_graph(n, edges):
    d = [sum(i in e for e in edges) for i in range(n)]
    if min(d) == 0:
        return
    walk = operators(d, edges, 1)
    if not above(walk, Q(0)):
        return
    low, high = bracket(walk)
    s, b = min(d), Q(sum(d), n)
    square = s * sum(Q(1, di) for di in d) / n
    u = root_floor(square)
    for r in range(2, n):
        op = operators(d, edges, r)
        assert above(op, low * s / max(op[1]))
        # Use an upper bound on the walk gap and round the denominator down.
        assert above(op, high * s / (b * (root_floor(r) + u)**2))
        # At equal degrees the refined comparison is an equality. Use the
        # strict lower walk bracket and round its denominator upward.
        shift = square - s / b
        assert shift >= 0
        rad = root_floor(r - Q(s, max(d))) + root_floor(shift) + Q(2, 10**6)
        assert above(op, low * s / (s + b * rad**2))
        if s == max(d):
            assert above(op, low / r) and not above(op, high / r)


def attachment(m, s):
    edges = list(combinations(range(m), 2)) + [(i, m) for i in range(s)]
    d = [m - 1 + int(i < s) for i in range(m)] + [s]
    walk = operators(d, edges, 1)
    t = isqrt(m)
    assert above(walk, Q(t, t + 2))
    for r in range(2, m + 1):
        op = operators(d, edges, r)
        L, w, states = op
        k = r - 1
        x = [int(m in a) for a in states]
        energy = sum(x[i] * x[j] * v for i, row in enumerate(L) for j, v in enumerate(row))
        mass = sum(a * b for a, b in zip(x, w))
        var = Q(mass * (sum(w) - mass), sum(w))
        assert energy == s * comb(m - 1, k)
        assert var >= (m - 1) * k * comb(m - 1, k)
        assert not above(op, energy / var)
        assert energy / var <= Q(s, k * (m - 1))
        assert var >= Q((m - 1) * (s + k * (m - 1)) * comb(m - 1, k), m)
        assert energy / var <= Q(s * m, (s + k * (m - 1)) * (m - 1))
        if s >= 2 * r:
            boundary(d, edges, r, states)


def values(states):
    return {a: (prod(i + 2 for i in a) + sum(i**3 for i in a)) % 23 - 9
            for a in states}


def boundary(d, edges, r, states):
    """Extend each slice by the mean on each occupied component's boundary."""
    n, s, k = len(d), min(d), r - 1
    f = values(states)
    nbr = [set().union(*(set(e) for e in edges if i in e)) - {i} for i in range(n)]
    extra, total, outside = 0, 0, 0
    for chosen in combinations(range(n), k):
        b = frozenset(chosen)
        g = {i: f[b | {i}] for i in range(n) if i not in b}
        todo = set(b)
        while todo:
            component = {todo.pop()}
            while frontier := set().union(*(nbr[i] for i in component)) & todo:
                todo.difference_update(frontier)
                component.update(frontier)
            rim = set().union(*(nbr[i] for i in component)) - b
            assert 2 * len(rim) >= s
            z = Q(sum(g[i] for i in rim), len(rim))
            for i in component:
                g[i] = z
                extra += z**2
        for i, j in edges:
            total += (g[i] - g[j])**2
            if i not in b and j not in b:
                outside += (g[i] - g[j])**2
    energy = sum((f[a] - f[a ^ {i, j}])**2 for a in states
                 for i, j in edges if i in a and j not in a)
    assert outside == energy
    assert s * extra <= 2 * k * r * sum(z**2 for z in f.values())
    assert s * total <= (s + 12 * k * (2 * r + k * r**2)) * energy


def layer(n, r):
    """Check the product-orthogonal contraction and the weighted star."""
    sites = range(n)
    states = [frozenset(a) for a in combinations(sites, r)]
    f = values(states)
    for u in ([1] * n, [(-1)**i * (i + 1) for i in sites], [i % 3 for i in sites]):
        p = {a: prod(u[i] for i in a) for a in states}
        v = sum(p[a]**2 for a in states)
        z = sum(f[a] * p[a] for a in states)
        g = {a: v * f[a] - z * p[a] if v else f[a] for a in states}
        assert sum(p[a] * g[a] for a in states) == 0
        lhs = 0
        for b in combinations(sites, r - 1):
            lhs += sum(u[i] * g[frozenset(b) | {i}] for i in sites if i not in b)**2
        assert lhs <= (r - 1) * sum(i**2 for i in u) * sum(i**2 for i in g.values())

    M = {(i, j): sum((f[a] - f[a ^ {i, j}])**2
                     for a in states if i in a and j not in a)
         for i in sites for j in sites}
    for x in sites:
        w = [abs(i - x) * (1 + i % 3) for i in sites]
        square = sum(w[i] * w[j] * M[i, j] for i in sites for j in sites)
        assert square <= 2 * sum(w) * sum(w[i] * M[x, i] for i in sites)


if __name__ == "__main__":
    for n in range(2, 6):
        pairs = list(combinations(range(n), 2))
        for size in range(n - 1, len(pairs) + 1):
            for edges in combinations(pairs, size):
                test_graph(n, edges)
    for m in range(2, 8):
        for s in range(1, m + 1):
            attachment(m, s)
    for n in range(2, 10):
        for r in range(1, n):
            layer(n, r)
    print("Exact gap, cut, boundary, contraction and weighted star checks passed.")
