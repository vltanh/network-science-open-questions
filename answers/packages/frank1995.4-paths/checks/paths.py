"""Construct ordered rectangle transversals and test vertex deletions directly."""

from itertools import combinations, product
from random import Random


def before(p, q):
    return p[0] <= q[0] and q[1] <= p[1]


def crosses(p, q):
    return (not p[0].isdisjoint(q[0]) and not p[1].isdisjoint(q[1])
            and not before(p, q) and not before(q, p))


def hit(p, perm):
    return any(perm[x] in p[1] for x in p[0])


def nested_matching(n, family):
    """A bipartite matching with a node on each side for each active box."""
    vertices = list(range(n))
    nodes = vertices + list(family)
    nxt = {x: vertices + [p for p in family if x in p[0]] for x in vertices}
    for p in family:
        nxt[p] = sorted(p[1]) + [q for q in family if p != q and before(p, q)]
    predecessor = {}

    def augment(u, visited):
        for v in nxt[u]:
            if v in visited:
                continue
            visited.add(v)
            if v not in predecessor or augment(predecessor[v], visited):
                predecessor[v] = u
                return True
        return False

    for u in nodes:
        assert augment(u, set())
    successor = {u: v for v, u in predecessor.items()}
    perm = []
    seen = set()
    for x in vertices:
        y = successor[x]
        while y in family:
            assert y not in seen
            seen.add(y)
            y = successor[y]
        perm.append(y)
    assert seen == set(family) and sorted(perm) == vertices
    assert all(hit(p, perm) for p in family)
    return perm


def tighten(n, family):
    stack = []
    while True:
        k = next((p for p in family if any(crosses(p, q) for q in family)), None)
        if k is None:
            break
        stack.append((family, k))
        family = [p for p in family if not crosses(p, k)]
    perm = nested_matching(n, family)
    switches = 0
    while stack:
        family, k = stack.pop()
        missing = [p for p in family if not hit(p, perm)]
        while missing:
            a = min(missing, key=lambda p: len(p[0]))
            b = min((p for p in missing if before(a, p)), key=lambda p: len(p[1]))
            u = next(i for i in sorted(a[0] & k[0]) if perm[i] in k[1])
            v = next(i for i in sorted(k[0]) if perm[i] in b[1] & k[1])
            perm[u], perm[v] = perm[v], perm[u]
            after = [p for p in family if not hit(p, perm)]
            assert set(after) < set(missing)
            missing = after
            switches += 1
    return perm, switches


def all_gaps(n):
    for assignment in product(range(3), repeat=n):
        a, b = (frozenset(i for i, side in enumerate(assignment) if side == t)
                for t in (1, 2))
        if a and b:
            yield (a, b), frozenset(product(a, b))


def direct_connectivity(n, edges):
    """Search vertex deletions in order of size."""
    for k in range(n - 1):
        for keep in combinations(range(n), n - k):
            seen = {keep[0]}
            while True:
                more = seen | {v for u in seen for v in keep if (u, v) in edges}
                if more == seen:
                    break
                seen = more
            if len(seen) < len(keep):
                return k
    return n - 1


def orient(edges):
    return edges | {(v, u) for u, v in edges}


def check(n, gaps, edges, symmetric):
    m, boxes = 1, []
    for p, cells in gaps:
        s = len(p[0]) + len(p[1])
        if s >= m and cells.isdisjoint(edges):
            if s > m:
                m, boxes = s, []
            boxes.append(p)
    if symmetric:
        assert direct_connectivity(n, edges) == n - m
    perm, flips = tighten(n, boxes)
    assert sorted(perm) == list(range(n)) and all(hit(p, perm) for p in boxes)
    if not symmetric:
        return flips, set()
    added = {tuple(sorted((i, j))) for i, j in enumerate(perm)
             if i != j and (i, j) not in edges}
    if m == 1:
        assert not added
        return flips, set()
    for edge in sorted(added):
        if direct_connectivity(n, edges | orient(added - {edge})) > n - m:
            added.remove(edge)
    assert direct_connectivity(n, edges | orient(added)) > n - m
    assert edges.isdisjoint(orient(added))
    for edge in added:
        assert direct_connectivity(n, edges | orient(added - {edge})) == n - m
    adj = [set() for _ in range(n)]
    for u, v in orient(added):
        adj[u].add(v)
    assert all(len(row) <= 2 for row in adj)
    seen = set()
    for x in range(n):
        if x in seen:
            continue
        stack, size, degree = [x], 0, 0
        while stack:
            v = stack.pop()
            if v not in seen:
                seen.add(v)
                size += 1
                degree += len(adj[v])
                stack.extend(adj[v])
        assert degree == 2 * (size - 1) and size <= m
    return flips, added


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    rng = Random(19950408)
    flipped = False
    for n in range(2, 9):
        gaps = list(all_gaps(n))
        pairs = list(combinations(range(n), 2))
        for symmetric in [True, False]:
            cells = pairs if symmetric else pairs + [(v, u) for u, v in pairs]
            if n <= (5 if symmetric else 4):
                samples = product([False, True], repeat=len(cells))
            else:
                samples = ([rng.randrange(100) < t for _ in cells] for t in range(100))
            for sample in samples:
                edges = {e for e, keep in zip(cells, sample) if keep}
                flips, _ = check(n, gaps, orient(edges) if symmetric else edges, symmetric)
                flipped |= flips > 0
        for k in range(n - 1):
            join = orient({(i, j) for i, j in pairs if i < k})
            _, path = check(n, gaps, join, True)
            assert len(path) == n - k - 1 and all(i >= k for i, j in path)
        print(f"Passed order {n}")
    assert flipped
    print("Switches, permutations, vertex deletions, minimality and sharpness passed.")


if __name__ == "__main__":
    main()
