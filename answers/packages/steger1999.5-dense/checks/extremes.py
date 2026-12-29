"""Finite checks of the clique witnesses, conditional means and switching estimates."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial, prod

from orders import check_graph


def clique_target(n, d):
    """Expand one vertex of the cyclic construction into a complete graph."""
    assert 2 * d <= n and n * d % 2 == 0
    size = n - d + 1
    steps = list(range(1, d // 2 + 1))
    if d % 2:
        assert size % 2 == 0
        steps.append(size // 2)
    base = {tuple(sorted((i, (i + k) % size))) for i in range(size) for k in steps}
    adjacent = sorted(v for u, v in base if u == 0)
    assert len(adjacent) == d
    edges = [(u + d - 1, v + d - 1) for u, v in base if u]
    edges.extend(combinations(range(d), 2))
    edges.extend((i, v + d - 1) for i, v in enumerate(adjacent))
    return frozenset(edges)


def connected(n, d):
    edges = clique_target(n, d)
    assert set(combinations(range(d), 2)) <= edges
    adjacency = [set() for _ in range(n)]
    for u, v in edges:
        assert 0 <= u < v < n
        adjacency[u].add(v)
        adjacency[v].add(u)
    assert all(len(row) == d for row in adjacency)
    for k in range(d):
        for gone in combinations(range(n), k):
            unseen = set(range(n)).difference(gone)
            queue = [unseen.pop()]
            while queue:
                fresh = unseen.intersection(adjacency[queue.pop()])
                unseen.difference_update(fresh)
                queue.extend(fresh)
            assert not unseen


def conditional_counts(n, d):
    """Compute averages over all extensions of each live set without the recurrences."""
    edges = clique_target(n, d)
    m = len(edges)
    ell = d - 1

    def statistics(live):
        residual = Counter(u for e in live for u in e)
        loops = sum(comb(a, 2) for a in residual.values())
        blocked = loops + sum(residual[u] * residual[v] for u, v in edges.difference(live))
        return loops, blocked

    def average(t):
        loops = Q(ell * t * (t - 1), m - 1)
        return loops, loops + Q(ell**2 * t * (t - 1) * (m - t), (m - 1) * (m - 2))

    stats = {frozenset(s): statistics(s) for t in range(m + 1) for s in combinations(edges, t)}
    for live, (loops, blocked) in stats.items():
        q = len(live)
        if q > m - 3:
            continue
        a0, b0 = average(q)
        outside = edges.difference(live)
        for t in range(q, m + 1):
            a, b = average(t)
            r2 = Q(comb(m - t, 2), comb(m - q, 2))
            r3 = Q(comb(m - t, 3), comb(m - q, 3))
            expected_a = a + r2 * (loops - a0)
            expected_b = b + r3 * (blocked - b0) - (2 * ell - 1) * (r2 - r3) * (loops - a0)
            observed_a = observed_b = 0
            for extension in combinations(outside, t - q):
                x, y = stats[live.union(extension)]
                observed_a += x
                observed_b += y
            count = comb(m - q, t - q)
            assert observed_a == count * expected_a
            assert observed_b == count * expected_b


def pairings(points):
    """List each pairing of labelled points exactly once."""
    if not points:
        yield ()
        return
    first, *rest = points
    for i, second in enumerate(rest):
        for pairs in pairings(rest[:i] + rest[i + 1:]):
            yield ((first, second),) + pairs


def edge(a, b):
    return (a, b) if a < b else (b, a)


def switch_check(degrees):
    """Verify the admissible exchange on every pairing, including coincident loops."""
    labels = [i for i, d in enumerate(degrees) for _ in range(d)]
    for pairs in pairings(range(len(labels))):
        mate = {y: x for a, b in pairs for x, y in ((a, b), (b, a))}
        links = Counter(edge(labels[a], labels[b]) for a, b in pairs)
        support = {e for e in links if e[0] != e[1]}
        defect = len(pairs) - len(support)
        bad_count = 0
        for x, u in enumerate(labels):
            v = labels[mate[x]]
            bad = u == v or links[edge(u, v)] > 1
            bad_count += bad
            for y, w in enumerate(labels):
                z = labels[mate[y]]
                if v == w or u == z or edge(v, w) in support or edge(u, z) in support:
                    continue
                assert {u, v}.isdisjoint({w, z})
                updated = labels.copy()
                updated[x], updated[y] = updated[y], updated[x]
                image = {edge(updated[a], updated[b]) for a, b in pairs if updated[a] != updated[b]}
                if bad:
                    assert 1 <= len(image) - len(support) <= 2
                    assert updated[y] == updated[mate[x]] or edge(updated[y], updated[mate[x]]) in image
                if defect == 0:
                    assert len(image) == len(pairs)
        assert bad_count >= 2 * defect


def weighted_check(degrees):
    """Check the simplicity and interaction estimates by direct pairing enumeration."""
    size = sum(degrees)
    d = max(degrees)
    bound = size - 2 * d * (d + 1)
    assert size % 2 == 0 and bound > 0
    labels = [i for i, deg in enumerate(degrees) for _ in range(deg)]
    defects = Counter()
    simple = Counter()
    for pairs in pairings(range(size)):
        edges = frozenset(edge(labels[a], labels[b]) for a, b in pairs if labels[a] != labels[b])
        k = len(pairs) - len(edges)
        defects[k] += 1
        if k == 0:
            simple[edges] += 1
    assert sum(defects.values()) == prod(range(1, size, 2))
    assert set(simple.values()) == {prod(factorial(j) for j in degrees)}
    a = sum(j**2 + j**3 for j in degrees)
    u = sum(j**2 for j in degrees)
    w = sum(sum(degrees[x] * degrees[y] for x, y in edges) for edges in simple)
    assert 2 * bound * w <= len(simple) * u**2
    # Integrating the switching inequality gives a lower bound on the constant term.
    # The positive Taylor truncation is a rational lower bound on the exponential.
    rate = Q(a, 2 * bound)
    assert sum(defects.values()) <= defects[0] * sum(rate**k / factorial(k) for k in range(8))
    for t in (Q(1, 8), Q(1, 2), Q(3, 4), Q(1)):
        p = sum(c * t**k for k, c in defects.items())
        derivative = sum(k * c * t**(k - 1) for k, c in defects.items() if k)
        assert 2 * bound * derivative <= a * p


def main():
    for n in range(4, 15):
        for d in range(2, n // 2 + 1):
            if n * d % 2 == 0:
                connected(n, d)
    conditional_counts(6, 3)
    conditional_counts(7, 2)
    # The cubic targets on six vertices are the prism and the complete bipartite graph.
    prism = check_graph(6, clique_target(6, 3))
    bipartite = check_graph(6, ((u, v) for u in range(3) for v in range(3, 6)))
    assert 0 < 60 * prism + 10 * bipartite <= 1
    switch_check((2, 2, 2, 2))
    switch_check((3, 3, 2, 2))
    weighted_check((2, 2) + (1,) * 10)
    print("Clique connectivity, conditional counts, switches and weighted pairings verified.")


if __name__ == "__main__":
    main()
