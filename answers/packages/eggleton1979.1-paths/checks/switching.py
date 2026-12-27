"""Independent checks of the distance formula and local switches."""

from collections import Counter, deque
from itertools import combinations, product


def length(n, m):
    def need(d):
        return max(max(d, default=0), (sum(d) + 1) // 2)
    return need([max(0, a - b) for a, b in zip(n, m)]) + need(
        [max(0, b - a) for a, b in zip(n, m)])


def orthants():
    for dim, limit in ((0, 1), (1, 12), (2, 8), (3, 4), (4, 2)):
        box = list(product(range(limit + 1), repeat=dim))
        graph = {n: [] for n in box}
        for n in box:
            for k in (1, 2):
                for batch in combinations(range(dim), k):
                    m = tuple(x + (i in batch) for i, x in enumerate(n))
                    if m in graph:
                        graph[n].append(m)
                        graph[m].append(n)
        for start in box:
            q = deque([start])
            dist = {start: 0}
            while q:
                n = q.popleft()
                for m in graph[n]:
                    if m not in dist:
                        dist[m] = dist[n] + 1
                        q.append(m)
            assert all(dist[m] == length(start, m) for m in box)


def switch(edges, i, j):
    """The two alternative pairings of four ends."""
    a, b = edges[i]
    c, d = edges[j]
    rest = [edge for k, edge in enumerate(edges) if k not in (i, j)]
    return rest + [(a, c), (b, d)], rest + [(a, d), (b, c)]


def degree(edges):
    return Counter(x for e in edges for x in e)


def components(edges):
    adj = {v: set() for v in degree(edges)}
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    seen = set()
    for start in adj:
        if start in seen:
            continue
        part = {start}
        todo = [start]
        while todo:
            for v in adj[todo.pop()]:
                if v not in part:
                    part.add(v)
                    todo.append(v)
        seen.update(part)
        yield part


def disjoint(left, right):
    shift = 1 + max(degree(left))
    return left + [(a + shift, b + shift) for a, b in right]


def cycle(n):
    return [(i, (i + 1) % n) for i in range(n)]


def low_degrees():
    for r in range(1, 12):
        sample = disjoint(disjoint(cycle(r), cycle(r)), cycle(2 * r))
        counts = set()
        for i, j in combinations(range(len(sample)), 2):
            for e in switch(sample, i, j):
                assert degree(e) == degree(sample)
                counts.add(sum(len(c) == r for c in components(e)))
        assert {0, 1, 4} <= counts
        both = disjoint([(0, 1)], cycle(r))
        assert all([len(c) for c in components(e)] == [r + 2] for e in switch(both, 0, 1))

    # A loose end represents a tail going to infinity.
    for ends in range(2, 16):
        for lines in range(ends // 2 + 1):
            rays = ends - 2 * lines
            pairs = [(2 * i, 2 * i + 1) for i in range(lines + rays + 2)]
            loose = set(range(2 * lines)) | {2 * (lines + i) for i in range(rays)}
            outcomes = {sum(a in loose and b in loose for a, b in e)
                        for i, j in combinations(range(len(pairs)), 2)
                        for e in switch(pairs, i, j)}
            assert outcomes == {k for k in range(ends // 2 + 1) if abs(k - lines) <= 1}


def root_cycle(edges, root):
    """A shortest cycle through the root, allowing parallel edges."""
    best = len(edges) + 1
    for k, (a, b) in enumerate(edges):
        if root not in (a, b):
            continue
        dist = {a: 0}
        q = deque([a])
        while q:
            v = q.popleft()
            for j, (x, y) in enumerate(edges):
                if j == k or v not in (x, y):
                    continue
                w = x if v == y else y
                if w not in dist:
                    dist[w] = dist[v] + 1
                    q.append(w)
        if b in dist:
            best = min(best, dist[b] + 1)
    return best if best <= len(edges) else None


def rooted_witnesses():
    for arms in range(2, 9):
        for leaf in (0, 1):
            stem = [(0, 1)] + [(i, i + 1) for i in range(1, 13)]
            branches = [(0, k) for k in range(14, 14 + arms - 1 + leaf)]
            edges = stem + branches
            assert root_cycle(edges, 0) is None
            got = set()
            for i in range(1, 12):
                modified, _ = switch(edges, len(stem), i)
                assert degree(modified) == degree(edges)
                got.add(root_cycle(modified, 0))
            assert got == set(range(2, 13))


def tree_fragment(d):
    # Each end of the selected edge carries d-1 external branches.
    return [(0, 1)] + [(i, 2 + i * (d - 1) + j) for i in range(2) for j in range(d - 1)]


def tree_moves():
    for d in range(1, 9):
        left = tree_fragment(d)
        for e in range(1, 9):
            base = disjoint(left, tree_fragment(e))
            roots = {0, 1, 2 * d, 2 * d + 1}
            for merged in switch(base, 0, len(left)):
                deg = degree(merged)
                assert deg == degree(base)
                kinds = [{deg[x] for x in roots & c} for c in components(merged)]
                assert kinds == [{d, e}, {d, e}]
        for r in range(3, 9):
            base = disjoint(left, [(0, 1)] * r)
            for merged in switch(base, 0, len(left)):
                assert degree(merged) == degree(base)
                assert len(list(components(merged))) == 1
                assert max(Counter(merged).values()) >= 2
        if d <= 2:
            base = disjoint(left, [(0, 1), (1, 2), (2, 3)])
            for e in switch(base, 0, len(left) + 1):
                assert sorted(len(c) for c in components(e)) == [d + 2, d + 2]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    orthants()
    low_degrees()
    rooted_witnesses()
    tree_moves()
    print("Distances, cycle and tail counts, rooted witnesses and tree cuts passed.")
