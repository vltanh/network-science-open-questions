"""Tree partitions, finite exclusion models and the one-dimensional identities."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial


def rooted_trees(n):
    """Yield the required and optional edge tests for all labelled rooted trees."""
    pairs = list(combinations(range(n + 1), 2))

    def bit(i, j):
        return 1 << pairs.index((min(i, j), max(i, j)))

    for word in product(range(n + 1), repeat=n - 1):
        remaining = set(range(n + 1))
        adjacency = [set() for _ in range(n + 1)]
        for k, parent in enumerate(word):
            child = min(remaining - set(word[k:]))
            remaining.remove(child)
            adjacency[child].add(parent)
            adjacency[parent].add(child)
        a, b = remaining
        adjacency[a].add(b)
        adjacency[b].add(a)
        required = optional = 0
        previous = {0}
        seen = {0}
        while previous:
            current = set()
            for parent in previous:
                for child in adjacency[parent] - seen:
                    current.add(child)
                    required |= bit(child, parent)
                    for label in previous:
                        if label > parent:
                            optional |= bit(child, label)
            for i, j in combinations(current, 2):
                optional |= bit(i, j)
            seen.update(current)
            previous = current
        assert len(seen) == n + 1 and required.bit_count() == n
        yield required, optional


def graph_test(n):
    pairs = list(combinations(range(n + 1), 2))
    trees = list(rooted_trees(n))
    signed = []
    levels = []
    for tail in product(range(1, n + 1), repeat=n):
        values = (0,) + tail
        forbidden = sum(
            1 << k for k, (i, j) in enumerate(pairs) if values[i] == values[j]
        )
        parents = [
            sum(
                1 << k
                for k, (u, v) in enumerate(pairs)
                if i in (u, v) and values[u + v - i] == values[i] - 1
            )
            for i in range(1, n + 1)
        ]
        if all(parents):
            levels.append((forbidden, parents))
    for graph in range(1 << len(pairs)):
        seen = {0}
        for _ in range(n):
            for k, (i, j) in enumerate(pairs):
                if graph >> k & 1 and (i in seen or j in seen):
                    seen.update((i, j))
        signed.append((-1) ** (graph.bit_count() - n) if len(seen) == n + 1 else 0)
    # Subset transform of the signed connected indicator.
    for k in range(len(pairs)):
        for graph in range(len(signed)):
            if graph >> k & 1:
                signed[graph] += signed[graph ^ (1 << k)]
    for graph, value in enumerate(signed):
        admissible = sum(graph & req == req and not graph & opt for req, opt in trees)
        unlabelled_levels = sum(
            not graph & opt and all(graph & test for test in parents)
            for opt, parents in levels
        )
        assert value == admissible == unlabelled_levels


def multiply(a, b):
    return [
        sum(a[i] * b[n - i] for i in range(n + 1)) for n in range(min(len(a), len(b)))
    ]


def ratio(a, b):
    assert b[0] == 1
    q = []
    for n in range(len(a)):
        q.append(a[n] - sum(q[i] * b[n - i] for i in range(n)))
    return q


def derivative(a):
    return [j * c for j, c in enumerate(a) if j]


def log_series(a):
    return [0] + [v / F(i + 1) for i, v in enumerate(ratio(derivative(a), a))]


def branching(u, alpha):
    for m, x in enumerate(u):
        for n, y in enumerate(u[: len(u) - m]):
            assert x * y <= u[m + n]
        if m >= 2:
            assert x <= sum(
                (m - i + 1) * u[i] * u[m - i]
                for i in range((m + 2) // 3, (2 * m) // 3 + 1)
            )
    chi = [(n + 1) * v for n, v in enumerate(u)]
    square = multiply(chi, chi)
    cube = multiply(square, chi)
    for n, v in enumerate(derivative(chi)):
        assert v <= 2 * square[n] + (alpha * cube[n - 1] if n else 0)


def tonks(order):
    u = [F((n + 1) ** n, 2**n * factorial(n)) for n in range(order + 1)]
    q = [0] + [v / (j + 1) for j, v in enumerate(u)]
    assert log_series(q[1:]) == [v / F(2) for v in q[:-1]]
    assert multiply(u, [1] + [-v / 2 for v in q[1:-1]]) == q[1:]
    branching(u, F(1, 4))


def cyclic(size, excluded, order):
    group = tuple(range(size))
    C = len(excluded)

    def close(x, y):
        return (x - y) % size in excluded

    def cover(previous, x):
        return any(close(y, x) for y in previous)

    independent = [
        frozenset(level)
        for count in range(size + 1)
        for level in combinations(group, count)
        if not any(close(x, y) for x, y in combinations(level, 2))
    ]

    def partition(removed):
        out = [F(0)] * (order + 1)
        for level in independent:
            if not removed.intersection(level):
                out[len(level)] += F(-1, C) ** len(level)
        return out

    Z = partition(set())
    u = ratio(partition(excluded), Z)
    assert all(v > 0 for v in u)
    assert ratio(derivative(Z), Z) == [-F(size, C) * v for v in u[:-1]]
    branching(u, F(sum(not close(x, y) for x in excluded for y in excluded), C**2))

    sums = [F(0)] * order
    log_u = log_series(u)
    square = multiply(u, u)
    gap = {}
    for b in group:
        both = excluded | {(v + b) % size for v in excluded}
        pair = ratio(partition(both), Z)
        log_pair = log_series(pair)
        assert all(a <= c <= 2 * a for a, c in zip(log_u, log_pair))
        gap[b] = [c - a for a, c in zip(log_u, log_pair)]
        for n in range(order):
            sums[n] += square[n] - (0 if b in excluded else pair[n])
    for x, y in product(group, repeat=2):
        assert all(a + b >= c for a, b, c in zip(gap[x], gap[y], gap[(x + y) % size]))
    assert [s / C for s in sums] == derivative(u)

    # Independent dynamic program over sequences of occupied levels.
    starts = frozenset({0})
    transitions = {
        s: [t for t in independent if t and all(cover(s, v) for v in t)]
        for s in independent
    }
    ways = [Counter() for _ in range(order + 1)]
    ways[0][starts] = 1
    for n, layer in enumerate(ways):
        assert F(sum(layer.values()), C**n) == u[n]
        for prev, cnt in layer.items():
            for nxt in transitions[prev]:
                if n + len(nxt) <= order:
                    ways[n + len(nxt)][nxt] += cnt

    # Exhaust occupied levels up to a fixed test size. A retained location
    # is at an odd level, so its predecessors and children are unretained.
    limit = 5
    retained = (0, size // 2)
    assert not close(*retained)
    assert all(sum(close(x, v) for v in retained) <= 1 for x in group)
    counts = Counter()

    def visit(levels, n):
        # Count a base only if every occupied retained site is mandatory.
        ext = levels + [frozenset(), frozenset()]
        free = 0
        for l in range(1, len(levels) + 1, 2):
            for x in retained:
                others = ext[l] - {x}
                if x in ext[l]:
                    if all(cover(others, y) for y in ext[l + 1]):
                        break
                elif cover(ext[l - 1], x) and not cover(others, x):
                    free += 1
            else:
                continue
            break
        else:
            counts[n, free] += 1
        for nxt in transitions[levels[-1]]:
            if n + len(nxt) <= limit:
                visit(levels + [nxt], n + len(nxt))

    visit([starts], 0)
    for j in range(limit + 1):
        counted = sum(c * comb(m, j - k) for (k, m), c in counts.items() if k <= j)
        assert counted == u[j] * C**j


def verify():
    for n in range(1, 5):
        graph_test(n)
    tonks(40)
    cyclic(7, {0, 1, 6}, 12)
    cyclic(11, {0, 2, 9}, 12)
    cyclic(12, {0, 1, 2, 10, 11}, 12)
    cyclic(13, {0, 1, 4, 9, 12}, 12)
    print(
        "Tree partitions, cyclic cavity and mixture tests, and rod coefficients verified."
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    verify()
