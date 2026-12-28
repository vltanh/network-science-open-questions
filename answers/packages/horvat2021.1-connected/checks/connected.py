#!/usr/bin/env python3
"""Finite checks for connected switches, split factors and word repair."""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product


def pair(i, j):
    return (i, j) if i < j else (j, i)


def degrees(n, g):
    count = Counter(x for e in g for x in e)
    return tuple(count[i] for i in range(n))


def components(vertices, g):
    """Use undirected components even if g includes virtual edges."""
    blocks = {i: {i} for i in vertices}
    for i, j in g:
        if i in blocks and j in blocks and blocks[i] is not blocks[j]:
            block = blocks[i] | blocks[j]
            for x in block:
                blocks[x] = block
    return tuple(tuple(sorted(blocks[i])) for i in sorted(blocks)
                 if i == min(blocks[i]))


def graphs(n):
    edges = list(combinations(range(n), 2))
    for k in range(len(edges)+1):
        yield from map(frozenset, combinations(edges, k))


def moves(g, local=False):
    for (a, b), (u, v) in combinations(g, 2):
        if len({a, b, u, v}) < 4:
            continue
        for c, w in ((u, v), (v, u)):
            if local and pair(b, c) not in g and pair(a, w) not in g:
                continue
            new = {pair(a, c), pair(b, w)}
            if not g & new:
                yield g.difference({(a, b), (u, v)}) | new


def classes(states, local=False):
    unseen = set(states)
    while unseen:
        queue = [unseen.pop()]
        for g in queue:
            for h in moves(g, local):
                if h in unseen:
                    unseen.remove(h)
                    queue.append(h)
        yield frozenset(queue)


@lru_cache(None)
def remainder(d):
    """Test the split equality on the highest and lowest degrees."""
    order = sorted(range(len(d)), key=d.__getitem__, reverse=True)
    for i in range(1, len(d)):
        for j in range(i+1, len(d)+1):
            if sum(d[v] for v in order[:i]) - sum(d[v] for v in order[j:]) == i*(j-1):
                return order[i:j]
    return None


def signature(vertices, g):
    """Ordinary component sets at each successive split remainder."""
    vertices = sorted(vertices)
    pos = {x: i for i, x in enumerate(vertices)}
    internal = [(pos[i], pos[j]) for i, j in g if i in pos and j in pos]
    tail = remainder(degrees(len(pos), internal))
    if tail is None:
        return ()
    return tuple((block, signature(block, g))
                 for block in components([vertices[i] for i in tail], g))


def check_classes(n):
    connected, expected = defaultdict(set), defaultdict(set)
    for g in graphs(n):
        if len(components(range(n), g)) == 1:
            d = degrees(n, g)
            connected[d].add(g)
            expected[d, signature(range(n), g)].add(g)
    actual = set()
    for group in connected.values():
        actual.update(classes(group, True))
    assert actual == set(map(frozenset, expected.values()))


def virtual(n):
    """Restricted growth words represent partitions, with one star per block."""
    def visit(i, roots, g):
        if i == n:
            yield g
            return
        yield from visit(i+1, roots+(i,), g)
        for root in roots:
            yield from visit(i+1, roots, g | {(root, i)})
    yield from visit(0, (), frozenset())


def check_interpolation(n):
    """For each free degree and virtual partition check existence and reachability."""
    all_graphs = [(g, degrees(n, g)) for g in graphs(n)]
    all_graphs = [(g, d) for g, d in all_graphs if min(d)]
    for links in virtual(n):
        groups = defaultdict(set)
        for g, d in all_graphs:
            if len(g) + len(links) >= n-1:
                group = groups[d]
                if len(components(range(n), g | links)) == 1:
                    group.add(g)
        for group in groups.values():
            assert list(classes(group)) == [group]


def words(counts):
    if not any(counts):
        yield ()
        return
    for x, c in enumerate(counts):
        if c:
            counts[x] -= 1
            for w in words(counts):
                yield (x,) + w
            counts[x] += 1


def tree_word(w, n):
    """Root at zero. Verify cycle joining by decoding from the marked child."""
    w = list(w)
    if 0 not in w[:n-1]:
        j = w.index(0)
        w[0], w[j] = w[j], w[0]
    arrows = {i: w[i-1] for i in range(1, n)}
    parent = arrows.copy()
    child = min(i for i in arrows if not arrows[i])
    todo, cycles = set(arrows), {}
    while todo:
        i = min(todo)
        path = []
        while i in todo:
            todo.remove(i)
            path.append(i)
            i = arrows[i]
        if i in path:
            cycle = path[path.index(i):]
            h = max(cycle)
            cycles[h] = next(j for j in cycle if arrows[j] == h)
    prev = child
    for h in sorted(cycles):
        parent[prev] = h
        prev = cycles[h]
    parent[prev] = 0
    decoded = parent.copy()
    first, v = 0, child
    while parent[v]:
        if parent[v] > first:
            decoded[v], first = first, parent[v]
        v = parent[v]
    decoded[v] = first
    assert decoded == arrows
    tree = frozenset(pair(i, j) for i, j in parent.items())
    assert len(tree) == n-1 and len(components(range(n), tree)) == 1
    return tree, list(zip(w[n-1::2], w[n::2]))


def check_words(n):
    all_states, targets = defaultdict(list), defaultdict(set)
    for g in graphs(n):
        d = degrees(n, g)
        if tuple(sorted(d)) != d or not min(d) or not n-1 <= len(g) <= n+1:
            continue
        all_states[d].append(g)
        if len(components(range(n), g)) == 1:
            targets[d].add(g)
    repaired = False
    for d, states in targets.items():
        seen = set()
        for w in words([d[0]] + [c-1 for c in d[1:]]):
            tree, extras = tree_word(w, n)
            edges = tree | frozenset(pair(i, j) for i, j in extras)
            if len(edges) == len(tree)+len(extras) and all(i != j for i, j in extras):
                assert edges in states
                seen.add(edges)
                continue
            repaired = True
            g = max(all_states[d], key=lambda h: len(h & tree))
            labels = {i for e in g ^ tree for i in e}
            assert len(labels) <= 26*len(extras)
            assert all(i in labels and j in labels for i, j in extras)
            assert any(all(i in labels and j in labels for i, j in h ^ tree)
                       for h in states)
        assert seen == states
    assert repaired


def examples():
    # A split factor with two nonuniversal clique vertices.
    seed = frozenset({(0, 1), (0, 6), (1, 7), (2, 3), (4, 5)}
                     | set(product(range(2), range(2, 6))))
    queue = [seed]
    for g in queue:
        for h in moves(g):
            if h not in queue:
                queue.append(h)
    assert sorted(map(len, classes(queue, True))) == [2, 2, 2]
    assert len({signature(range(8), g) for g in queue}) == 3

    # Distinct copies in a loopless multigraph contribute separately.
    def proposals(g, h):
        hits = 0
        for i, j in combinations(range(len(g)), 2):
            a, b = g[i]
            u, v = g[j]
            keep = [e for k, e in enumerate(g) if k not in (i, j)]
            for c, w in ((u, v), (v, u)):
                hits += sorted(keep + [pair(a, c), pair(b, w)]) == h
        return hits
    g = [(1, 2), (1, 2), (2, 3), (3, 4)]
    h = [(1, 2), (1, 3), (2, 3), (2, 4)]
    assert (proposals(g, h), proposals(h, g)) == (2, 1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to run the checks")
    for n in range(2, 7):
        check_classes(n)
    for n in range(2, 6):
        check_interpolation(n)
    check_words(5)
    examples()
    print("Flip classes, prescribed exterior, word repair and multiplicities passed.")
