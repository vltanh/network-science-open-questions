"""Check the induced strip construction and its transfer inequalities over integers."""

from functools import cache
from itertools import combinations, product


def partition(vertices, edges):
    labels = {v: 1 << i for i, v in enumerate(sorted(vertices))}
    adj = {i: 0 for i in labels.values()}
    for x, y in edges:
        adj[labels[x]] |= labels[y]
        adj[labels[y]] |= labels[x]

    @cache
    def count(mask):
        if not mask:
            return 1
        first = mask & -mask
        rest = first ^ mask
        total = 0
        options = rest & adj[first]
        while options:
            i = options & -options
            options ^= i
            total += count(rest ^ i)
        return total

    def solve(holes):
        assert len(set(holes)) == len(holes)
        return count(((1 << len(labels)) - 1) ^ sum(labels[u] for u in holes))

    return solve


def strip(n):
    vertices = set()
    for y in [0, 4]:
        x = 0
        for a in [5, 7] * n:
            for t in [y - 1, y + 1]:
                vertices.update((s, t) for s in range(x, x + a - 1))
            vertices.update([(x, y), (x + a - 2, y), (x + a - 1, y)])
            if x == 0:
                vertices.add((-1, y))
            x += a
        assert x == 12 * n
    for x in [-2, 12 * n]:
        vertices.update((x, y) for y in range(5))
    assert len(vertices) == 52 * n + 12
    edges = [(p, q) for p in vertices
             for q in [(p[0] + 1, p[1]), (p[0], p[1] + 1)] if q in vertices]
    degree = {p: 0 for p in vertices}
    for p, q in edges:
        degree[p] += 1
        degree[q] += 1
    assert set(degree.values()) == {2, 3}
    assert sum(d == 3 for d in degree.values()) == 8 * n
    count = partition(vertices, edges)
    z = count([])
    assert z == 2 ** (2 * n + 1)
    for x, y in combinations(vertices, 2):
        if (sum(x) + sum(y)) % 2:
            value = count([x, y])
            assert z <= 16 * value and value <= z

    sites = [(*u, level) for u in vertices for level in range(3)]
    thick = [((*u, i), (*v, i)) for u, v in edges for i in range(3)]
    thick.extend(((*u, i), (*u, i + 1)) for u in vertices for i in range(2))
    full = partition(sites, thick)
    link = transfer(1)
    unit = multiply(transfer(10, True), link, transfer(14, True))
    row = multiply(*([multiply(unit, link)] * (n - 1)), unit)

    def trace(left, right):
        value = multiply(row, right, list(zip(*row)), left)
        return sum(v[i] for i, v in enumerate(value))

    total = trace(transfer(7), transfer(7))
    pair = trace(transfer(7, holes=[(3, 0)]), transfer(7, holes=[(3, 1)]))
    assert total == full([])
    assert pair == full([(-2, 2, 0), (12 * n, 2, 1)])
    assert pair >= row[1][0] ** 2


def slab(n, cycle=False):
    vertices = list(product(range(n), range(3)))
    edges = [((x, i), (x, i + 1)) for x in range(n) for i in range(2)]
    edges.extend(((x, i), ((x + 1) % n, i)) for x in range(n if cycle else n - 1)
                 for i in range(3))
    return partition(vertices, edges)


def transfer(n, cycle=False, holes=()):
    count = slab(n, cycle)
    boundary = n // 2 if cycle else n - 1

    def entry(x, y):
        sites = list(holes)
        sites.extend((u, i) for u, mask in [(0, x), (boundary, y)]
                     for i in range(3) if mask >> i & 1)
        if len(set(sites)) < len(sites):
            return 0
        return count(sites)

    return [[entry(x, y) for y in range(8)] for x in range(8)]


def multiply(a, *others):
    for b in others:
        a = [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]
    return a


def reflected_blocks(a, swap):
    # Masks 1 and 4 are the outer singletons.
    classes = {0: [[0], [3, 6]], 1: [[1, 4], [7]], -1: [[2]], 2: [[5]]}
    charge = {x: q for q, groups in classes.items() for group in groups for x in group}
    for i, j in product(range(8), repeat=2):
        if a[i][j]:
            assert charge[j] == (1 - charge[i] if swap else charge[i])
    result = {}
    for q, groups in classes.items():
        target = classes[1 - q if swap else q]
        block = []
        for group in groups:
            rows = [[sum(a[x][y] for y in column) for column in target] for x in group]
            assert all(row == rows[0] for row in rows)
            block.append(rows[0])
        result[q] = block
    return result


def rates():
    link = transfer(1)
    first = transfer(10, True)
    second = transfer(14, True)
    assert reflected_blocks(link, True) == {
        0: [[2, 1], [1, 0]], 1: [[1, 1], [1, 0]], -1: [[1]], 2: [[1]]}
    assert reflected_blocks(first, False) == {
        0: [[1452, 836], [418, 242]], 1: [[746, 209], [418, 121]], -1: [[144]], 2: [[22]]}
    assert reflected_blocks(second, False) == {
        0: [[20172, 11644], [5822, 3362]], 1: [[10166, 2911], [5822, 1681]],
        -1: [[1764]], 2: [[82]]}
    end = multiply(first, link, second)
    assert end[1][0] > 0
    m = reflected_blocks(multiply(end, link), False)
    assert m[-1] == [[144 * 82]] and m[2] == [[22 * 1764]]
    for q, t, d, lo in [(0, 73194880, 273370944, 73194876), (1, 74149320, 78105984, 74149318)]:
        (a, b), (c, h) = m[q]
        assert min(a, b, c, h) > 0
        assert (a + h, a * h - b * c) == (t, d)
        assert 2 * lo > t and lo * (lo - t) + d < 0 < (lo + 1) * (lo + 1 - t) + d
    assert 100 * 74149318 > 101 * 73194877
    assert transfer(7) == multiply(*([link] * 7))
    assert transfer(7, holes=[(3, 0)])[1][1] > 0
    assert transfer(7, holes=[(3, 1)])[0][0] > 0


if __name__ == "__main__":
    rates()
    for size in [1, 2, 3]:
        strip(size)
    print("Odd strip checks passed.")
