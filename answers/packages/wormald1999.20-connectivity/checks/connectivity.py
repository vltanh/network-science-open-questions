"""Finite checks of prefix, cut and vertex deletion estimates."""

from fractions import Fraction
from itertools import combinations


def incidence_bounds():
    """Test both estimates, including small exceptional prefixes."""
    exceptions = set()
    for d in range(3, 17):
        for h in range(d):
            for r in range(25):
                for j in range(40):
                    if r <= j and 3 * r <= h + 2 * j:
                        assert 6 * r <= 5 * j + min(j, 2 * h)
                    if d * r > min(h + 2 * j, h + j + r * (r - 1) // 2):
                        continue
                    if 6 * r > 5 * j:
                        assert (r, j, h) == (1, 1, d - 1)
                        exceptions.add(d)
    assert exceptions == set(range(3, 17))


def regular_graphs(n, d):
    """Add each edge at its smaller endpoint."""
    adjacent = [set() for _ in range(n)]

    def advance(v):
        if v == n:
            yield [frozenset(x) for x in adjacent]
            return
        choices = [w for w in range(v + 1, n) if len(adjacent[w]) < d]
        for selected in combinations(choices, d - len(adjacent[v])):
            adjacent[v].update(selected)
            for w in selected:
                adjacent[w].add(v)
            yield from advance(v + 1)
            for w in selected:
                adjacent[w].remove(v)
            adjacent[v].difference_update(selected)

    yield from advance(0)


def reachable_after_deletion(adj, vertices, deleted):
    remaining = vertices.difference(deleted)
    seen = {min(remaining)}
    while True:
        new = set.union(seen, *(adj[v] for v in seen)) & remaining
        if new == seen:
            return seen == remaining
        seen = new


def cut(adj, subset):
    return sum(len(adj[v] - subset) for v in subset)


def neighborhood(adj, subset):
    return set().union(*(adj[v] for v in subset)) - subset


def check_graph(adj):
    vertices = set(range(len(adj)))
    d = len(adj[0])
    assert all(len(a) == d and v not in a for v, a in enumerate(adj))
    assert all(v in adj[w] for v in vertices for w in adj[v])
    outcomes = [reachable_after_deletion(adj, vertices, X)
                for i in range(d) for X in combinations(vertices, i)]
    subsets = [set(S) for k in range(1, len(vertices) // 2 + 1)
               for S in combinations(vertices, k)]
    expansion = min(Fraction(cut(adj, S), len(S)) for S in subsets)
    bad = []
    for S in subsets:
        outside = neighborhood(adj, S)
        assert cut(adj, S) <= d * len(outside)
        for v in S:
            inside = len(adj[v] & S)
            assert cut(adj, S - {v}) == cut(adj, S) - d + 2 * inside
        if len(outside) < d:
            bad.append(S)
            assert len(S) >= 2
            if d == 3 and len(S) == 2:
                assert len(outside) == 2
                for v in outside:
                    assert len(neighborhood(adj, S | {v})) <= 2
    separators = [S for S in bad if vertices - S - neighborhood(adj, S)]
    assert all(outcomes) == (not separators)
    eps = expansion / 2
    if eps > 0 and all(eps * len(S) >= d * d for S in bad):
        assert all(outcomes)
    if expansion <= 1:
        witness = min((S for S in subsets if cut(adj, S) <= expansion * len(S)), key=len)
        assert min(len(adj[v] & witness) for v in witness) >= 2
    return bad


def cubic_cases():
    adj = [set(range(v // 4 * 4, v // 4 * 4 + 4)) - {v} for v in range(8)]
    assert check_graph(adj)
    for v, w, x in [(2, 3, 6), (3, 2, 7), (6, 7, 2), (7, 6, 3)]:
        adj[v].remove(w)
        adj[v].add(x)
    assert {0, 1} in check_graph(adj)
    assert reachable_after_deletion(adj, set(range(8)), [])
    assert not reachable_after_deletion(adj, set(range(8)), [2, 3])


if __name__ == "__main__":
    incidence_bounds()
    cubic_cases()
    for n in range(4, 8):
        for d in range(3, n):
            if n * d % 2 == 0:
                for graph in regular_graphs(n, d):
                    check_graph(graph)
    print("Prefix inequalities, pruning, neighborhoods and path checks passed.")
