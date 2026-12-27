"""Finite pairing, inventory, horizon and degree-two boundary checks."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
from math import inf


def pairings(ends):
    if not ends:
        yield ()
        return
    for i, y in enumerate(ends[1:], 1):
        for other in pairings(ends[1:i] + ends[i + 1:]):
            yield ((ends[0], y),) + other


def switches(pairs, boundary=None):
    for i, j in combinations(range(len(pairs)), 2):
        if boundary is not None and not (i < boundary <= j):
            continue
        (a, b), (c, d) = pairs[i], pairs[j]
        rest = tuple(edge for h, edge in enumerate(pairs) if h not in {i, j})
        yield rest + ((a, c), (b, d))
        yield rest + ((a, d), (b, c))


def normalize(edges):
    return tuple(sorted(tuple(sorted(e)) for e in edges))


@cache
def graph_type(edges):
    support = sorted(set(v for e in edges for v in e))
    return min(normalize((mapping[x], mapping[y]) for x, y in edges)
               for labels in permutations(range(len(support)))
               for mapping in [dict(zip(support, labels))])


@cache
def pieces(edges):
    groups = []
    for x, y in edges:
        group = {x, y}
        for g in groups.copy():
            if group & g:
                groups.remove(g)
                group |= g
        groups.append(group)
    return tuple(tuple(e for e in edges if e[0] in g) for g in groups)


def types(graph):
    return Counter(graph_type(e) for e in pieces(graph))


def signed(before, after):
    return frozenset((i, after[i] - before[i])
                     for i in before.keys() | after.keys() if before[i] != after[i])


def finite(degrees):
    vertices = tuple(v for v, d in enumerate(degrees) for _ in range(d))
    stubs = tuple(range(len(vertices)))
    def project(p):
        return normalize((vertices[x], vertices[y]) for x, y in p)

    rules = set()
    direct = defaultdict(set)
    inventories = {}
    for p in pairings(stubs):
        g = project(p)
        t = graph_type(g)
        stock = types(g)
        inventories[t] = stock
        for q in switches(p):
            u = graph_type(project(q))
            if u != t:
                direct[t].add(u)
        gs = pieces(g)
        for size in (1, 2):
            for subset in combinations(gs, size):
                local = sum(subset, ())
                consume = types(normalize(local))
                for changed in switches(local, len(subset[0]) if size == 2 else None):
                    give = types(normalize(changed))
                    assert sum(give.values()) <= 2
                    delta = signed(consume, give)
                    if delta:
                        rules.add((frozenset(consume.items()), delta))
    assert len({frozenset(s.items()) for s in inventories.values()}) == len(inventories)
    for t, stock in inventories.items():
        effects = {d for take, d in rules if all(k <= min(2, stock[i]) for i, k in take)}
        assert effects == {signed(stock, inventories[u]) for u in direct[t]}
        assert len(effects) == len(direct[t])
    reached = {next(iter(inventories))}
    while (larger := reached.union(*(direct[t] for t in reached))) != reached:
        reached = larger
    assert reached == inventories.keys()


def horizon():
    # A single finite count C_1 and all longer cycle counts infinite.
    rules = [(2, 0), (1, 0), (0, 1), (0, 2), (0, 0)]
    def run(m, word):
        for take, give in word:
            if m < take:
                return None
            m += give - take
        return m

    for k in range(1, 6):
        word = ((2, 0),) * k
        assert run(2*k, word) == 0 and run(2*k-1, word) is None
        for word in product(rules, repeat=k):
            for t in (0, 1, 2):
                for m in range(2*k + t, 2*k + t + 4):
                    l, r = run(m, word), run(2*k + t, word)
                    assert (l is None) == (r is None)
                    if l is not None:
                        assert min(t, l) == min(t, r)
                        assert l - m == sum(b - a for a, b in word)


def tails():
    # All cycles and all paths longer than K2 have infinite count.
    # Reversal of a switch with two isolated edges preserves both.
    values = [0, 1, 2, 3, 4, inf]
    for r, d, p in product(values, repeat=3):
        x = r, d, p
        neighbors = {(r, d, p + 1)}
        if p:
            neighbors.add((r, d, p - 1))
        if r >= 2:
            neighbors.update((r - 2, d + 1, p + b) for b in (0, 1))
        if d:
            neighbors.update((r + 2, d - 1, p - b) for b in (0, 1) if p >= b)
        neighbors.discard(x)
        if p == inf:
            expected = ((r == inf and d == 0) or (d == inf and r < 2)
                        or (max(r, d) < inf and ((r >= 2) != (d >= 1))))
        else:
            expected = p == 0 and ((r == d == inf) or (d == 0 and r < 2))
        assert (len(neighbors) == 1) == expected


if __name__ == "__main__":
    for sequence in [(2,), (2, 2), (1, 1, 2, 2, 2), (2, 2, 2, 2),
                     (3, 3, 1, 1), (4, 2, 2), (5, 3), (3, 3, 2, 2),
                     (1, 1, 1, 1, 2, 2)]:
        finite(sequence)
    horizon()
    tails()
    print("Finite switches, clipped counts, sharp words and tail cases passed.")
