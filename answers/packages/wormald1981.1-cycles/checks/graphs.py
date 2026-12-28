"""Finite checks for uniform labelled pseudographs. Run with standard Python 3.11 or later."""

from itertools import combinations_with_replacement, product
from math import factorial, prod


def matrices(d):
    """Use one multiplicity for each unordered pair, with doubled diagonals."""
    n = len(d)
    a = [[0] * n for _ in d]
    left = list(d)

    def visit(i, j):
        if i == n:
            yield tuple(map(tuple, a))
        elif j == n:
            if not left[i]:
                yield from visit(i + 1, i + 1)
        else:
            cap = left[i] // 2 if i == j else min(left[i], left[j])
            for m in range(cap + 1):
                a[i][j] = a[j][i] = m * (1 + (i == j))
                left[i] -= m
                left[j] -= m
                yield from visit(i, j + 1)
                left[i] += m
                left[j] += m

    yield from visit(0, 0)


def edges(g):
    return [(i, j) for i, row in enumerate(g) for j, m in enumerate(row)
            if i <= j for _ in range(m // (1 + (i == j)))]


def cycles(g):
    """Vertex masks of simple cycles, with loops and digons checked separately."""
    n = len(g)
    found = {1 << i for i in range(n) if g[i][i]}
    for i in range(n):
        for j in range(i):
            if g[i][j] >= 2:
                found.add((1 << i) | (1 << j))

    def walk(start, x, mask):
        if mask.bit_count() >= 3 and g[x][start]:
            found.add(mask)
        for y in range(start + 1, n):
            if g[x][y] and not mask & (1 << y):
                walk(start, y, mask | (1 << y))

    for i in range(n):
        walk(i, i, 1 << i)
    return found


def components(g, keep):
    parts = []
    while keep:
        start = keep & -keep
        queue = [start.bit_length() - 1]
        part = start
        keep ^= start
        while queue:
            x = queue.pop()
            for y, m in enumerate(g[x]):
                if m and (keep >> y) & 1:
                    keep ^= 1 << y
                    part |= 1 << y
                    queue.append(y)
        parts.append(part)
    return parts


def edge_deletions(n, es):
    """Minimize directly over subsets of labelled edge copies."""
    best = float("inf")
    for removed in range(1 << len(es)):
        if removed.bit_count() >= best:
            continue
        state = [{v} for v in range(n)]
        cyclic = [False] * n
        for i, (x, y) in enumerate(es):
            if (removed >> i) & 1:
                continue
            if state[x] == state[y]:
                cyclic[x] = True
            else:
                both = state[x] | state[y]
                for v in both:
                    state[v] = both
        if len({min(state[v]) for v in range(n) if cyclic[v]}) > 1:
            best = removed.bit_count()
    return best


def thresholds(g, brute=False):
    n = len(g)
    vertices = range(n)
    all_v = (1 << n) - 1
    d = tuple(map(sum, g))
    es = edges(g)
    cv = cycles(g)
    cyclic = [any(a & b == a for a in cv) for b in range(1 << n)]
    cost = min((sum(d[i] - 2 for i in vertices if (a >> i) & 1) for a in cv),
               default=float("inf"))
    vertex = by_sides = n - 1
    point = edge = by_boundary = float("inf")
    min_p = min(sum(bool(row[j]) for j in vertices if j != i) for i, row in enumerate(g))
    for u in range(1 << n):
        parts = components(g, u)
        if len(parts) > 1:
            vertex = min(vertex, n - u.bit_count())
            if sum(cyclic[p] for p in parts) >= 2:
                point = min(point, n - u.bit_count())
        s = u.bit_count()
        if not (0 < 2 * s <= n):
            continue
        t = inside = out = 0
        for x, y in es:
            a, b = (u >> x) & 1, (u >> y) & 1
            inside += a * b
            if a != b:
                out |= 1 << (y if a else x)
                t += 1
        b = out.bit_count()
        if min(d) >= 3 and inside + t <= s + b:
            assert b >= min_p
            if cyclic[u]:
                assert b >= cost
        rest = all_v ^ (u | out)
        if rest:
            by_sides = min(by_sides, b)
        if cyclic[u] and cyclic[rest]:
            by_boundary = min(by_boundary, b)
        if cyclic[u] and cyclic[all_v ^ u]:
            edge = min(edge, t)
        assert inside < s or cyclic[u]
    assert vertex == by_sides and point == by_boundary
    if brute:
        assert edge == edge_deletions(n, es)
    if min(d) >= 3 and n > 2 * (max(d) + 1) * cost:
        assert max(point, edge) <= cost
    return vertex, point, edge, min_p, cost


def evaluate(d):
    n = len(d)
    order = range(n)
    mass = sum(d)
    radius = max(d)
    k = radius ** 3 + 2
    f = [[0] * n for _ in order]
    factor = prod(map(factorial, d))
    seen = set()
    stubs = 0
    failures = {r: 0 for r in range(3, min(d) + 1)}
    marks = {r: set() for r in failures}
    for g in matrices(d):
        assert tuple(map(sum, g)) == d and g not in seen
        seen.add(g)
        divisor = 1
        for i, j in product(order, repeat=2):
            f[i][j] += int(g[i][j] > 0)
            if i == j:
                loops = g[i][j] // 2
                divisor *= 2 ** loops * factorial(loops)
            elif i < j:
                divisor *= factorial(g[i][j])
        assert factor % divisor == 0
        stubs += factor // divisor
        if not failures:
            continue
        vertex, *_ = thresholds(g, n <= 4 and mass <= 16)
        for r in failures:
            if vertex < r:
                failures[r] += 1
                continue
            low = [i for i in order if d[i] <= r + 1]
            for i in low:
                x, y = [j for j in order if j != i and g[i][j]][:2]
                h = list(map(list, g))
                for u, v, delta in [(i, x, -1), (i, y, -1), (i, i, 1), (x, y, 1)]:
                    h[u][v] += delta
                    h[v][u] += delta
                assert [j for j in low if h[j][j]] == [i]
                assert sum(m > 0 for m in h[i]) - 1 < r
                mark = (tuple(map(tuple, h)), x, y)
                assert mark not in marks[r]
                marks[r].add(mark)
    total = len(seen)
    assert stubs == prod(range(1, mass, 2))
    for i, row in enumerate(f):
        assert mass * max(row) <= k * total
        assert sum(row) <= d[i] * total
        penalty = radius * (2 * k + 2)
        assert mass * d[i] * total <= (mass + penalty) * sum(row)
    for r, bad in failures.items():
        low = sum(x <= r + 1 for x in d)
        assert low * (total - bad) == len(marks[r]) <= mass * bad
        assert all(h in seen and h[x][y] for h, x, y in marks[r])
    return total


def cubic(kind, size=4):
    """Replace part of a prism while keeping the graph cubic."""
    x, y = 2 * size, 2 * size + 1
    g = [[0] * (y + 1) for _ in range(y + 1)]

    def change(i, j, delta=1):
        g[i][j] += delta
        g[j][i] += delta

    for i in range(size):
        change(i, (i + 1) % size)
        change(size + i, size + (i + 1) % size)
        change(i, i + size)
    change(0, 1, -1)
    if kind == "loop":
        extra = [(0, x), (1, x), (x, y), (y, y)]
    elif kind == "digon":
        extra = [(0, x), (x, y), (x, y), (y, 1)]
    else:
        change(0, size - 1, -1)
        extra = [(0, x), (0, y), (x, y), (x, 1), (y, size - 1)]
    for i, j in extra:
        change(i, j)
    assert all(sum(row) == 3 for row in g)
    return g


def main():
    for n in range(1, 5):
        for d in combinations_with_replacement(range(6), n):
            if sum(d) % 2 == 0:
                evaluate(d)
    for d in [(3, 3, 3, 3, 4), (3, 3, 4, 4, 4), (3,) * 6]:
        print(d, "uniform matrices", evaluate(d))
    for level, kind in enumerate(("loop", "digon", "triangle"), 1):
        assert thresholds(cubic(kind, 6)) == (level,) * 5
    assert thresholds(cubic("triangle"), True) == (3, float("inf"), 3, 3, 3)
    weighted = cubic("digon")
    weighted[3][3] += 2
    assert min(c.bit_count() for c in cycles(weighted)) == 1
    assert thresholds(weighted) == (2,) * 5
    assert not list(matrices((3,) * 3))
    assert list(matrices(())) == [()]
    print("Counting, marking, deletion and cycle checks passed.")


if __name__ == "__main__":
    main()
