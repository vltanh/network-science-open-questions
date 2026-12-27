"""Exact checks of walk times, circulations and subdivision constraints."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def inverse(rows):
    n = len(rows)
    work = [[Q(t) for t in row] + [Q(i == j) for j in range(n)]
            for i, row in enumerate(rows)]
    for j in range(n):
        pivot = next(i for i in range(j, n) if work[i][j])
        work[pivot], work[j] = work[j], work[pivot]
        z = work[j][j]
        work[j] = [a / z for a in work[j]]
        for i in range(n):
            if i != j and (factor := work[i][j]):
                work[i] = [a - factor * b for a, b in zip(work[i], work[j])]
    return [row[n:] for row in work]


def canonical(n, edges):
    """Try orders within each degree class. Equal keys imply isomorphism."""
    deg = Counter(x for edge in edges for x in edge)
    groups = [tuple(i for i in range(n) if deg[i] == d)
              for d in sorted(set(deg.values()))]
    options = product(*(permutations(g) for g in groups))
    best = None
    for parts in options:
        order = [i for p in parts for i in p]
        label = {x: i for i, x in enumerate(order)}
        key = tuple(sorted((min(label[x], label[y]), max(label[x], label[y]))
                           for x, y in edges))
        if best is None or key < best:
            best = key
    return best


def small_connected():
    """Removing a leaf of a spanning tree preserves connectedness."""
    graphs = {()}
    for n, known in enumerate([1, 2, 6, 21, 112, 853], 2):
        graphs = {canonical(n, edges + tuple((i, n - 1) for i in range(n - 1)
                                             if mask >> i & 1))
                  for edges in graphs for mask in range(1, 1 << (n - 1))}
        assert len(graphs) == known
        for edges in sorted(graphs):
            yield n, edges


def walk(n, edges):
    """Solve the discrete first-step equations afresh for each target."""
    adjacency = [[0] * n for _ in range(n)]
    for u, v in edges:
        adjacency[u][v] += 1
        adjacency[v][u] += 1
    hit = {}
    for t in range(n):
        others = [u for u in range(n) if u != t]
        A = [[(u == v) - Q(adjacency[u][v], sum(adjacency[u])) for v in others]
             for u in others]
        hit[t, t] = Q(0)
        for u, row in zip(others, inverse(A)):
            hit[u, t] = sum(row)
    return tuple(hit[u, v] + hit[v, u] for u, v in edges)


def inclusion(n, edges):
    """Compute spanning-tree inclusion probabilities by subset enumeration."""
    total = 0
    counts = [0] * len(edges)
    for tree in combinations(range(len(edges)), n - 1):
        parts = list(range(n))
        for i in tree:
            u, v = edges[i]
            a, b = parts[u], parts[v]
            if a == b:
                break
            parts = [a if x == b else x for x in parts]
        else:
            total += 1
            for i in tree:
                counts[i] += 1
    assert total
    return tuple(Q(c, total) for c in counts)


def columns(n, edges):
    """Return the columns of a signed fundamental cycle basis."""
    forest = [[] for _ in range(n)]
    basis = []
    for i, (u, v) in enumerate(edges):
        parent = {v: None}
        todo = [v]
        while todo and u not in parent:
            p = todo.pop()
            for x, j, s in forest[p]:
                if x not in parent:
                    parent[x] = p, j, s
                    todo.append(x)
        if u not in parent:
            forest[u].append((v, i, 1))
            forest[v].append((u, i, -1))
            continue
        z = [0] * len(edges)
        z[i] = 1
        while u != v:
            u, j, s = parent[u]
            z[j] = s
        assert all(sum(z[k] * ((x == a) - (x == b)) for k, (a, b) in enumerate(edges))
                   == 0 for x in range(n))
        basis.append(z)
    assert len(basis) == len(edges) + 1 - n
    return [tuple(z[i] for z in basis) for i in range(len(edges))]


def compress(cols):
    return [max(col, tuple(-v for v in col)) for col in cols]


def response(cols, lengths):
    """Evaluate the diagonal on the series classes by a weighted Gram inverse."""
    mass = Counter()
    for j, length in zip(compress(cols), lengths, strict=True):
        assert length > 0
        mass[j] += length
    rank = len(cols[0])
    gram = [[sum(mass[v] * v[i] * v[j] for v in mass) for j in range(rank)]
            for i in range(rank)]
    M = inverse(gram)
    diag = {v: dot(v, [dot(row, v) for row in M]) for v in mass}
    assert sum(mass[v] * diag[v] for v in mass) == rank
    return tuple(diag[v] for v in compress(cols))


def cycle_supports(n, edges):
    """Enumerate simple circuits of a simple graph, encoded as bit masks."""
    nbr = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        nbr[u].append((v, 1 << i))
        nbr[v].append((u, 1 << i))
    masks = set()
    for start in range(n):
        todo = [(start, {start}, 0)]
        while todo:
            u, seen, mask = todo.pop()
            for v, bit in nbr[u]:
                if v == start and len(seen) >= 3:
                    masks.add(mask | bit)
                elif v > start and v not in seen:
                    todo.append((v, seen | {v}, mask | bit))
    return masks


def check_isolation(n, edges, cols):
    masks = cycle_supports(n, edges)
    classes = compress(cols)
    for i, col in enumerate(classes):
        group = sum(1 << j for j, v in enumerate(classes) if v == col)
        through = [mask for mask in masks if mask >> i & 1]
        assert bool(through) == any(col)
        if through:
            assert any(x & y == group for x in through for y in through)
    if n == 4 and len(edges) == 6:
        # Fixing a Hamilton cycle in advance would be too restrictive.
        tour = next(mask for mask in masks if mask.bit_count() == 4)
        assert all((tour & mask).bit_count() != 1 for mask in masks)


def check_graph(n, edges):
    times = walk(n, edges)
    cols = columns(n, edges)
    diag = response(cols, [1] * len(cols))
    assert all(t == 2 * len(edges) * (1 - p) for t, p in zip(times, diag))
    assert all(t == 2 * len(edges) * p for t, p in zip(times, inclusion(n, edges)))
    balanced = len(set(times)) == 1
    if balanced:
        assert times[0] == 2 * (n - 1)
        assert not any(map(any, cols)) or all(map(any, cols))
    return balanced, cols

def subdivide(n, edges, lengths):
    paths = []
    for (u, v), length in zip(edges, lengths, strict=True):
        path = [u, *range(n, n + length - 1), v]
        paths.extend(zip(path, path[1:]))
        n += length - 1
    return n, tuple(paths)


def check_subdivisions():
    # Suppressing chains in the seven-vertex example gives the first core.
    core = [(0, 1), (1, 0), (0, 2), (2, 0), (1, 2)]
    cols = columns(3, core)
    assert response(cols, [2, 2, 2, 2, 1]) == (Q(1, 3),) * 5
    for lengths in product(range(1, 5), repeat=5):
        expected = lengths[:4] == (2 * lengths[4],) * 4
        assert (len(set(response(cols, lengths))) == 1) == expected
    split = [(0, 1), (1, 0), (2, 3), (3, 2), (1, 2), (3, 0)]
    cols = columns(4, split)
    assert compress(cols)[4] == compress(cols)[5]
    for lengths in product(range(1, 5), repeat=6):
        expected = lengths[:4] == (2 * sum(lengths[4:]),) * 4
        assert (len(set(response(cols, lengths))) == 1) == expected
    for lengths, expected in [([4, 4, 4, 4, 1, 1], True),
                              ([6, 6, 6, 6, 1, 2], True),
                              ([6, 6, 6, 6, 2, 2], False)]:
        n, edges = subdivide(4, split, lengths)
        assert (len(set(walk(n, edges))) == 1) == expected


def check_wheels():
    for n in range(3, 13):
        edges = [(i, (i + 1) % n) for i in range(n)] + [(i, n) for i in range(n)]
        cols = columns(n + 1, edges)
        assert len(set(compress(cols))) == 2 * n
        if n <= 4:
            for lengths in product((1, 2), repeat=2 * n):
                test = len(set(response(cols, lengths))) == 1
                assert test == (n == 3 and len(set(lengths)) == 1)
        for x, y in product(range(1, 5), repeat=2):
            lengths = [x] * n + [y] * n
            diag = response(cols, lengths)
            assert (len(set(diag)) == 1) == (n == 3 and x == y)
            gram = [[x * (i == j) + y * (2 * (i == j) - ((i + 1) % n == j)
                     - ((j + 1) % n == i)) for j in range(n)] for i in range(n)]
            M = inverse(gram)
            assert M[0][0] == diag[0]
            assert 2 * (M[0][0] - M[0][1]) == diag[n]
            for i in range(1, n):
                assert Q(x, y) * M[0][i] == M[0][i-1] + M[0][(i+1) % n] - 2 * M[0][i]


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for n, edges in small_connected():
        _, cols = check_graph(n, edges)
        check_isolation(n, edges, cols)
    print("Connected simple graphs through order seven passed.")
    for n, edges, balanced in [
        (1, [(0, 0)], True),
        (2, [(0, 1), (0, 0)], False),
        (2, [(1, 0), (0, 1), (0, 1)], True),
        (3, [(0, 1), (1, 0), (1, 2)], False),
        (5, [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0)], True),
        (7, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 5),
             (3, 6), (4, 6), (5, 6)], True),
    ]:
        assert check_graph(n, edges)[0] == balanced
    check_subdivisions()
    check_wheels()
    print("Boundary networks, class totals and wheel checks passed.")


if __name__ == "__main__":
    main()
