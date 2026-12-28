"""Exact finite checks for switches of regular directed graphs."""

from itertools import combinations, permutations, product


def regular(n, d):
    """Generate labelled loopless rows, capping column sums at d."""
    left = [d] * n

    def fill(i):
        if i == n:
            yield frozenset()
            return
        available = [x for x in range(n) if x != i and left[x]]
        for row in combinations(available, d):
            for x in row:
                left[x] -= 1
            if max(left) <= n - i - 1:
                for rest in fill(i + 1):
                    yield rest.union((i, x) for x in row)
            for x in row:
                left[x] += 1

    yield from fill(0)


def tree(g, a):
    seen = {a}
    edges = set()
    for _ in range(len(g)):
        arc = next(((i, j) for i, j in g if (i in seen) != (j in seen)), None)
        if arc is None:
            break
        edges.add(arc)
        seen.update(arc)
    return seen, edges


def components(g):
    rest = {a for a, _ in g}
    while rest:
        block, _ = tree(g, min(rest))
        yield block
        rest -= block


def connected(g):
    return len(list(components(g))) == 1


def switch(g, e, f):
    b, x = e
    c, y = f
    assert e in g and f in g and len({b, c, x, y}) == 4
    assert (b, y) not in g and (c, x) not in g
    return g - {e, f} | {(b, y), (c, x)}


def proposals(g):
    for e, f in combinations(sorted(g), 2):
        b, x = e
        c, y = f
        if len({b, c, x, y}) == 4 and (b, y) not in g and (c, x) not in g:
            yield e, f


def relay(g, e, f):
    b, x = e
    c, y = f
    if (b, c) in g or (c, b) in g:
        return [(e, f)]

    def row(i):
        return {j for a, j in g if i == a}

    common = row(b) & row(c)
    if not common:
        return []
    for z in sorted(common):
        for i, j, u, v in [(b, c, x, y), (c, b, y, x)]:
            if v not in row(z):
                last = [((j, v), (z, u)), ((i, u), (z, v))]
                if u in row(z):
                    return last
                h = min(row(z) - row(i) - {i})
                return [((i, u), (z, h)), last[0], ((i, h), (z, v))]
            spare = row(i) - row(z) - {z}
            if u in row(z) and spare:
                h = min(spare)
                return [((i, h), (z, v)), ((j, v), (z, u)), ((i, u), (z, h))]
    assert not row(x) & (row(b) | row(c))
    h = min(row(x))
    return [((z, y), (x, h)), (f, (z, x)), (e, (z, y)), ((z, h), (x, y))]


def verify_local(g, e, f, path):
    row = g
    for a, b in path:
        assert (a[0], b[0]) in row or (b[0], a[0]) in row
        row = switch(row, a, b)
        assert connected(row)
    assert row == switch(g, e, f)


def test_local():
    lengths = set()
    for n in range(4, 6):
        for d in range(2, n):
            for g in regular(n, d):
                assert connected(g)
                for e, f in proposals(g):
                    path = relay(g, e, f)
                    lengths.add(len(path))
                    verify_local(g, e, f, path)
    assert lengths == {1, 2, 3, 4}


def test_sparse():
    for g in regular(6, 2):
        if not connected(g):
            arcs = choices(g)
            close = arcs[-1][0], arcs[0][1]
            assert decode(join(g, arcs), close) == g
            continue
        for e, f in proposals(g):
            route = relay(g, e, f)
            if not route:
                continue
            verify_local(g, e, f, route)


def test_cycles():
    for n in range(4, 9):
        for order in permutations(range(1, n)):
            cycle = (0,) + order
            g = set(zip(cycle, cycle[1:] + (0,)))
            for e, f in proposals(g):
                assert len(list(components(switch(g, e, f)))) == 2


def choices(g):
    return [(max(i for i, j in g if j == v), v)
            for v in sorted(map(max, components(g)))]


def join(g, arcs):
    links = {(i, arcs[(k + 1) % len(arcs)][1]) for k, (i, _) in enumerate(arcs)}
    return g - set(arcs) | links


def decode(g, close):
    """Cut a specified closing arc and follow a shortest directed path."""
    t, s = close
    queue = [[s]]
    seen = {s}
    for path in queue:
        if path[-1] == t:
            break
        for i, j in sorted(g - {close}):
            if i == path[-1] and j not in seen:
                queue.append(path + [j])
                seen.add(j)
    assert path[-1] == t
    entries = [k for k, v in enumerate(path) if v == max(path[:k + 1])]
    links = {(path[k - 1], path[k]) for k in entries}
    internal = {(path[k - 1], path[j]) for j, k in zip(entries, entries[1:] + [0])}
    return g - links | internal


def change(g, order, f):
    """Change the selected arc in the first block."""
    e = order[0]
    u, v = e
    x, y = f
    r, s = order[-1][0], order[1][1]

    def via(a):
        return change(g, order, a) + change(g, [a] + order[1:], f)

    if e == f:
        return []
    if u == x:
        return [((r, v), f)]
    if v == y:
        return [((u, s), f)]
    if (x, v) in g:
        return via((x, v))
    if (u, y) in g:
        return via((u, y))
    if e == (y, x) or tree(g - {e, f}, u)[0] != tree(g, u)[0]:
        return via(min(a for a in g - {e} if a[0] == u))
    if x != v:
        return [((r, v), f), ((u, s), (x, v))]
    return [((u, s), f), ((r, v), (u, y))]


def interchange(g, order):
    def reserve(a):
        u, v = a
        block, edges = tree(g - {a}, u)
        return min((p, q) for p, q in g - edges if p in block and p != u and q != v)

    a, b = order[:2]
    (u, v), (x, y) = a, b
    r, s = order[-1][0], order[2][1]
    (i, j), (k, m) = reserve(a), reserve(b)
    return [((i, j), (k, m)), ((r, v), (u, y)), (a, (x, s)), ((i, m), (k, j))]


def verify(g, moves, expected):
    assert connected(g)
    for a, b in moves:
        g = switch(g, a, b)
        assert connected(g)
    assert g == expected


def test_joinings():
    # Each directed triangle has both orientations of every edge.
    a, b, c, d = (set(permutations(range(i, i + 3), 2)) for i in range(0, 12, 3))
    merged = switch(a | b, (0, 1), (3, 4))
    for parts in [(a, b), (merged, c), (a, b, c), (merged, c, d)]:
        g = set.union(*parts)
        arcs = choices(g)
        h = join(g, arcs)
        assert decode(h, (arcs[-1][0], arcs[0][1])) == g
        for e, f in proposals(g):
            z = switch(g, e, f)
            assert len(h - join(z, choices(z))) <= 10
        for order in map(list, product(*parts)):
            start = join(g, order)
            if len(order) >= 3:
                target = [order[1], order[0]] + order[2:]
                verify(start, interchange(g, order), join(g, target))
            for f in parts[0]:
                moves = change(g, order, f)
                assert len(moves) <= 3
                verify(start, moves, join(g, [f] + order[1:]))
            z = switch(g, order[0], order[1])
            assert start == join(z, [(order[1][0], order[0][1])] + order[2:])


if __name__ == "__main__":
    test_cycles()
    test_local()
    test_sparse()
    test_joinings()
    print("Cycle obstruction, local simulations and connected joinings passed.")
