#!/usr/bin/env python3
"""Exercise the retraction, local interpolation and flip simulations."""

from collections import Counter, deque
from itertools import combinations, permutations


def pair(i, j):
    return (i, j) if i < j else (j, i)


def regular(n, d):
    """Visit each labelled graph by completing vertices from left to right."""
    def visit(i, left, graph):
        if i == n:
            yield graph
            return
        for row in combinations([v for v in range(i+1, n) if left[v]], left[i]):
            residual = list(left)
            for v in row:
                residual[v] -= 1
            if any(k >= n-i-1 for k in residual[i+1:]):
                continue
            yield from visit(i+1, residual, graph.union((i, v) for v in row))

    yield from visit(0, [d]*n, frozenset())


def adjacency(n, g):
    A = [set() for _ in range(n)]
    for i, j in g:
        A[i].add(j)
        A[j].add(i)
    return A


def path(A, source, target, avoid=()):
    queue = deque([[source]])
    seen = {source, *avoid}
    while queue:
        route = queue.popleft()
        if route[-1] == target:
            return route
        for y in sorted(A[route[-1]] - seen):
            seen.add(y)
            queue.append(route + [y])
    return []


def forest(n, g):
    A = adjacency(n, g)
    todo = set(range(n))
    components, tree = [], set()
    while todo:
        a = min(todo)
        todo.remove(a)
        block, queue = {a}, [a]
        while queue:
            x = queue.pop()
            for y in sorted(A[x] & todo):
                tree.add(pair(x, y))
                block.add(y)
                todo.remove(y)
                queue.append(y)
        components.append(block)
    return components, tree


def connected(n, g):
    return len(forest(n, g)[0]) == 1


def support(g, h):
    return {x for e in g ^ h for x in e}


def switch(g, a, b, c, w, flip=False):
    assert len({a, b, c, w}) == 4
    assert not flip or pair(b, c) in g
    old = {pair(a, b), pair(c, w)}
    new = {pair(a, c), pair(b, w)}
    assert old <= g and not new & g
    return (g - old) | new


def moves(n, g):
    adj = adjacency(n, g)
    for b, c in permutations(range(n), 2):
        for a in adj[b] - adj[c] - {c}:
            for w in adj[c] - adj[b] - {b}:
                yield a, b, c, w


def cyclic(g, n):
    """Compute the nonbridges independently by deleting each edge."""
    A = adjacency(n, g)
    result = set()
    for x, y in g:
        A[x].remove(y)
        A[y].remove(x)
        if path(A, x, y):
            result.add((x, y))
        A[x].add(y)
        A[y].add(x)
    return result


def chain(n, g):
    components, _ = forest(n, g)
    if len(components) == 1:
        return g
    A = adjacency(n, cyclic(g, n))
    entries = sorted(max(v for v in block if A[v]) for block in components)
    exits = [min(A[v]) for v in entries]
    cuts = {pair(v, x) for v, x in zip(entries, exits)}
    links = {pair(x, v) for x, v in zip(exits, entries[1:] + entries[:1])}
    assert not g & links
    h = (g - cuts) | links
    assert connected(n, h)
    flags = adjacency(n, cyclic(h, n))
    assert all(bool(x) == bool(y) for x, y in zip(A, flags))
    first, last = entries[0], exits[-1]
    closing = pair(last, first)
    seq = path(adjacency(n, h - {closing}), first, last)
    record, mark, recovered = -1, None, h - {closing}
    for i, v in enumerate(seq):
        if flags[v] and v > record:
            if mark is not None:
                recovered = (recovered - {pair(seq[i-1], v)}) | {pair(mark, seq[i-1])}
            record = mark = v
    assert recovered | {pair(mark, last)} == g
    return h


def local(n, start, move, cases):
    """Return a legal flip sequence for a connected switch."""
    A = adjacency(n, start)
    a, b, c, w = move
    target = switch(start, *move)
    g, route = start, []

    def flip(i, j, k, l):
        nonlocal g
        g = switch(g, i, j, k, l, True)
        route.append((i, j, k, l))
        assert len(support(start, g)) <= 16 and connected(n, g)

    P = path(A, b, c, [a, w])
    if not P:
        P = path(A, a, w, [b, c])
        if P:
            a, b, c, w = b, a, w, c
    detour = None
    if not P:
        common = adjacency(n, start & target)
        for i, j, k, l in ((a, b, c, w), (b, a, w, c), (c, w, a, b), (w, c, b, a)):
            Q = path(common, j, l, [i, k])
            R = path(common, k, l, [i, j])
            if Q and R:
                a, b, c, w = i, j, k, l
                break
        assert Q and R and set(Q) & set(R) == {w}
        u, v = Q[-2], R[-2]
        z = min(A[v] - A[w] - {w, R[-3]})
        assert z not in {a, b, c, w, u, v}
        flip(u, w, v, z)
        detour = (u, v, w, z)
        cases["detour", c in A[v]] += 1
        A = adjacency(n, g)
        P = path(A, b, c, [a, w])
    assert P and P[0] == b and P[-1] == c
    if len(P) == 2:
        cases["direct"] += 1
        flip(a, b, c, w)
    elif a in A[P[1]]:
        cases["blocked"] += 1
        x = min(A[b] - A[P[1]] - {P[1]})
        restore = []
        for j in range(1, len(P)-1):
            l = x if j == 1 else P[j-1]
            flip(l, b, P[j], P[j+1])
            restore.append((l, P[j], b, P[j+1]))
        flip(a, b, c, w)
        for op in reversed(restore):
            flip(*op)
    else:
        cases["reversal"] += 1
        order = [a, *P, w]

        def exchange(i):
            flip(*order[i-1:i+3])
            order[i], order[i+1] = order[i+1], order[i]

        for i in range(1, len(P)):
            exchange(i)
        for i in range(len(P)-2, 0, -1):
            exchange(i)
        for last in range(len(P)-1, 2, -1):
            for i in range(2, last):
                exchange(i)
        assert order == [a, *reversed(P), w]
    if detour:
        flip(*detour)
    assert g == target and len(route) <= 3*n*n
    return route


def join(n, g, h, radius):
    assert connected(n, h)
    assert len(support(g, h)) <= radius


def sparse(n, g, h):
    A = support(g, h)
    same = g & h
    blocks, tree = forest(n, same)
    block = max(blocks, key=len)
    avoid = A.union(*(adjacency(n, g)[x] for x in A))
    buffer = []
    for x, y in sorted(same - tree):
        if x in block and not {x, y} & avoid:
            buffer.append((x, y))
            avoid.update([x, y])
        if len(buffer) == len(g - h):
            break
    assert len(buffer) == len(g - h)

    def attach(start, finish):
        p = start
        labels = {}
        for (a, b), (x, y) in zip(sorted(start - finish), buffer, strict=True):
            p = switch(p, a, b, x, y)
            labels[x], labels[y] = a, b
            join(n, start, p, 40)
        return p, labels

    p, labels = attach(g, h)
    q, final = attach(h, g)
    assert Counter(labels.values()) == Counter(final.values())
    pending = set(labels)
    for x in labels:
        pending.remove(x)
        if labels[x] == final[x]:
            continue
        y = min(y for y in pending if labels[y] == final[x])
        p = switch(p, labels[x], x, y, labels[y])
        labels[x], labels[y] = labels[y], labels[x]
        join(n, g, p, 40)
    assert p == q


def dense(n, g, h):
    A = support(g, h)
    base = frozenset(e for e in g if not set(e) <= A)
    blocks, tree = forest(n, base)
    assert 1 < len(blocks) <= len(A)
    cuts = [min(e for e in base - tree if e[0] in B and not set(e) & A)
            for B in blocks]

    def normalize(start):
        p = start
        x, first = cuts[0]
        for a, b in cuts[1:]:
            p = switch(p, x, first, b, a)
            x = a
            join(n, start, p, 60)
        left = set(A)
        for i in sorted(A):
            left.remove(i)
            adj = adjacency(n, p)
            chosen = adj[i] & left
            order = sorted(left, key=lambda j: (-len(adj[j] & (left | {i})), j))
            desired = set(order[:len(chosen)])
            for w, j in zip(sorted(chosen - desired), sorted(desired - chosen), strict=True):
                adj = adjacency(n, p)
                z = min((adj[j] & left) - adj[w] - {w})
                p = switch(p, i, w, j, z)
                join(n, start, p, 60)
        return p

    assert normalize(g) == normalize(h)


def cubic(g, n):
    """Complete free ports by bridges to subdivided copies of the tetrahedron."""
    out = set(g)
    for i, row in enumerate(adjacency(n, g)):
        for _ in range(3 - len(row)):
            out.update(combinations(range(n+1, n+5), 2))
            out.remove((n+1, n+2))
            out.update([(i, n), (n, n+1), (n, n+2)])
            n += 5
    assert all(len(x) == 3 for x in adjacency(n, out))
    return n, frozenset(out)


def examples(cases):
    for size in (3, 4):
        cycle = {pair(j, (j+1) % size) for j in range(size)}
        b, u, c, w = size, size+1, 1, 0
        cycle.update([pair(u, w), (b, u)])
        n, g = cubic(cycle, size+2)
        a = min(adjacency(n, g)[b] - {u})
        op = (a, b, c, w)
        local(n, g, op, cases)
        sparse(n, g, switch(g, *op))

    # The largest label lies only on bridges, even inside its component.
    m, root = cubic([], 1)
    rename = lambda i: m-1-i
    g = frozenset(pair(rename(i), rename(j)) for i, j in root)
    assert not adjacency(m, cyclic(g, m))[m-1]
    g |= frozenset(combinations(range(m, m+4), 2))
    g |= frozenset(combinations(range(m+4, m+8), 2))
    n = m+8
    base = chain(n, g)
    for i, op in enumerate(moves(n, g)):
        if i % 11 == 0:
            nxt = chain(n, switch(g, *op))
            assert len(base - nxt) <= 10 and len(support(base, nxt)) <= 20

    # Disjoint cliques of degree 101 with two cyclic orders of attachments.
    size = 102
    cliques = [set(combinations(range(i*size, (i+1)*size), 2)) for i in range(3)]
    full = frozenset().union(*cliques)
    g = chain_cliques(full, [0, size, 2*size])
    h = chain_cliques(full, [0, 2*size, size])
    dense(3*size, g, h)


def chain_cliques(g, starts):
    old = {(x, x+1) for x in starts}
    new = {pair(x+1, y) for x, y in zip(starts, starts[1:] + starts[:1])}
    return (g - old) | new


def main():
    cases = Counter()
    for n in range(4, 8):
        for d in range(2, n):
            if n*d % 2:
                continue
            states = {g: chain(n, g) for g in regular(n, d)}
            assert max(Counter(states.values()).values()) <= n*d+1
            for g in states:
                for op in moves(n, g):
                    h = switch(g, *op)
                    assert len(states[g] - states[h]) <= 10
                    if g == states[g] and h == states[h]:
                        local(n, g, op, cases)
    for i, g in enumerate(regular(8, 3)):
        if i % 97 or not connected(8, g):
            continue
        for op in moves(8, g):
            if connected(8, switch(g, *op)):
                local(8, g, op, cases)
    examples(cases)
    assert all(cases[k] for k in ["direct", "blocked", "reversal",
                                 ("detour", True), ("detour", False)])
    print("Cycle records, retraction, interpolation and local flips passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
