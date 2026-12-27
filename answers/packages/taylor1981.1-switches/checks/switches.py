"""Small exact tests using edge copies, vertex deletion and graph search."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations


def graph(edges):
    return tuple(sorted((min(u, v), max(u, v)) for u, v in edges))


def degrees(n, edges):
    result = [0] * n
    for u, v in edges:
        result[u] += 1
        result[v] += 1
    return tuple(result)


def connectivity(n, edges):
    adjacent = [set() for _ in range(n)]
    for u, v in edges:
        adjacent[u].add(v)
        adjacent[v].add(u)
    for k in range(n - 1):
        for removed in combinations(range(n), k):
            left = set(range(n)).difference(removed)
            stack = [left.pop()]
            while stack:
                new = left.intersection(adjacent[stack.pop()])
                left.difference_update(new)
                stack.extend(new)
            if left:
                return k
    return n - 1


def switches(edges, loops):
    for i, j in combinations(range(len(edges)), 2):
        a, b = edges[i]
        c, d = edges[j]
        if not loops and len({a, b, c, d}) != 4:
            continue
        base = edges[:i] + edges[i + 1:j] + edges[j + 1:]
        for added in (((a, c), (b, d)), ((a, d), (b, c))):
            other = graph(base + added)
            if other != edges:
                yield other


def compare(n, loops, g, h, isolated, isomorphic):
    assert g != h and degrees(n, g) == degrees(n, h)
    assert connectivity(n, g) == connectivity(n, h) == 1
    images = (graph((p[u], p[v]) for u, v in h) for p in permutations(range(n)))
    assert (g in images) == isomorphic
    neighbors = set(switches(g, loops))
    assert all(degrees(n, e) == degrees(n, g) for e in neighbors)
    if isolated:
        assert {connectivity(n, e) for e in neighbors} == ({0, 2} if loops else {2})
    else:
        assert h in neighbors


def obstructions():
    for a, b in ((1, 1), (2, 3), (5, 2)):
        for t in (1, 2, 3, 9):
            g = graph([(0, 1)] * a + [(0, 2)] * b + [(0, 3), (1, 2)] * t)
            h = graph([(0, 1)] * a + [(0, 2)] * (b + t) + [(1, 3)] * t)
            compare(4, False, g, h, t >= 2, False)
    for p in (1, 2, 3, 12):
        g = graph([(0, 0)] * p + [(0, 1), (1, 2)] * 2)
        h = graph([(0, 0)] * (p - 1) + [(1, 1)] + [(0, 1), (0, 2)] * 2)
        compare(3, True, g, h, True, p == 1)


def realizations(target, k):
    """Assign loops and upper triangle rows subject to remaining degrees."""
    n = len(target)
    left = list(target)
    earlier = [0] * n

    def visit(i, edges):
        if i == n:
            if connectivity(n, edges) == k:
                yield edges
            return
        for loops in range(left[i] // 2 + 1):
            copies = left[i] - 2 * loops
            for row in combinations_with_replacement(range(i + 1, n), copies):
                need = Counter(row)
                if earlier[i] + len(need) < k:
                    continue
                if any(left[j] < m for j, m in need.items()):
                    continue
                for j, m in need.items():
                    left[j] -= m
                    earlier[j] += 1
                more = ((i, i),) * loops + tuple((i, j) for j in row)
                yield from visit(i + 1, edges + more)
                for j, m in need.items():
                    left[j] += m
                    earlier[j] -= 1

    yield from visit(0, ())


def tight_orders():
    for n in range(2, 8):
        k = n - 2
        for low in range(0, n + 1, 2):
            target = (k + 1,) * (n - low) + (k,) * low
            pending = set(realizations(target, k))
            assert bool(pending) == (low > 0 or n >= 4)
            for edges in pending:
                assert degrees(n, edges) == target
                assert all(u != v for u, v in edges)
            if pending:
                stack = [pending.pop()]
                while stack:
                    for other in switches(stack.pop(), False):
                        if other in pending:
                            pending.remove(other)
                            stack.append(other)
                assert not pending, target


if __name__ == "__main__":
    obstructions()
    tight_orders()
    print("Switches, vertex cuts, relabellings and degree fibres passed.")
