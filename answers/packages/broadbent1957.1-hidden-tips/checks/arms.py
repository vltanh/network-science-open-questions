"""Exact finite checks for the invisible tips and the fixed-probability tree."""

from collections import Counter, defaultdict, deque
from fractions import Fraction
from math import comb


def arms(length, phase, span):
    for i in range(-span, span + 1):
        if i < span:
            yield (i, 0), (i + 1, 0)
        for j in range(-length, length):
            yield (i, j), (i, j + 1)
        if i % 2 == phase:
            yield (i, -length), (i, length)


def branches(phase, span):
    for i in range(-span, span + 1):
        if i < span:
            yield (i, 0), (i + 1, 0)
        sizes = (0, 3) if i % 2 == phase else (1, 1)
        for j, size in enumerate(sizes, start=1):
            yield (i, 0), (i, j)
            for k in range(size):
                yield (i, j), (i, j, k)


def adjacency(edges):
    graph = defaultdict(list)
    for x, y in edges:
        graph[x].append(y)
        graph[y].append(x)
    return graph


def distances(graph):
    origin = (0, 0)
    dist = {origin: 0}
    queue = deque([origin])
    while queue:
        x = queue.popleft()
        for y in graph[x]:
            if y not in dist:
                dist[y] = dist[x] + 1
                queue.append(y)
    return dist


def walks(graph, n):
    def visit(v, path):
        if len(path) == n + 1:
            return 1
        return sum(visit(u, path | {u}) for u in graph[v] if u not in path)

    return visit((0, 0), {(0, 0)})


def local_data(edges, horizon):
    edges = list(edges)
    dist = distances(adjacency(edges))
    # An edge with both ends in the last sphere or beyond cannot affect first contact.
    local = {e for e in edges if min(dist[x] for x in e) < horizon}
    return dist, local


def encode(edges, dist, indices):
    labels = {(0, 0): 0}
    for x in dist:
        labels.setdefault(x, len(labels))
    graph = [[] for _ in labels]
    for x, y in edges:
        bit = 1 << indices[x, y]
        graph[labels[x]].append((bit, labels[y]))
        graph[labels[y]].append((bit, labels[x]))
    return graph, [dist[x] for x in labels]


def cluster(mask, data):
    graph, dist = data
    queue = [0]
    seen = {0}
    radius = 0
    for v in queue:
        for bit, u in graph[v]:
            if mask & bit and u not in seen:
                queue.append(u)
                seen.add(u)
                radius = max(radius, dist[u])
    return radius, len(seen)


def tips(length, horizon):
    da, ea = local_data(arms(length, 1, horizon), horizon)
    db, eb = local_data(arms(length, 0, horizon), horizon)
    assert da == db
    states = {e: i for i, e in enumerate(sorted(ea | eb))}
    a, b = encode(ea, da, states), encode(eb, db, states)
    difference = Counter()
    good = Counter()
    for mask in range(1 << len(states)):
        ra, sa = cluster(mask, a)
        rb, sb = cluster(mask, b)
        assert ra == rb
        assert sa == sb or min(sa, sb) >= length + 1
        difference[mask.bit_count()] += (sa == length + 1) - (sb == length + 1)
        if ra == horizon:
            good[mask.bit_count()] += 1
    assert horizon >= length + 1
    for k in range(len(states) + 1):
        more = k - length - 1
        expected = 2 * comb(len(states) - length - 4, more) if more >= 0 else 0
        assert difference[k] == expected
    assert min(good) == horizon
    assert good[horizon] == sum(d == horizon for d in da.values())
    for a, b in [(13, 4), (37, 5)]:
        m = len(states) - horizon
        weight = sum(v * a ** (k - horizon) * b ** (len(states) - k)
                     for k, v in good.items())
        assert weight * pow(b, -m, a) % a == good[horizon] % a


def half(phase):
    horizon = 3
    dist, edges = local_data(branches(phase, horizon), horizon)
    graph = encode(edges, dist, {e: i for i, e in enumerate(sorted(edges))})
    law = Counter(cluster(mask, graph)[0] for mask in range(1 << len(edges)))
    return {r: Fraction(c, 1 << len(edges)) for r, c in law.items()}


def main():
    for length in range(1, 13):
        a, b = [adjacency(arms(length, phase, 4 * length)) for phase in (1, 0)]
        for k in range(4 * length + 1):
            delta = 2 * (length < k <= 2 * length) + 4 * sum(
                (-1) ** d for d in range(max(1, k - 2 * length), k - length))
            assert walks(b, k) - walks(a, k) == delta
    tips(1, 2)
    tips(2, 3)
    assert half(0) == half(1)
    assert walks(adjacency(branches(0, 2)), 2) == walks(adjacency(branches(1, 2)), 2) + 1
    print("Sphere events, walk counts, cluster sizes and rational recovery passed.")


if __name__ == "__main__":
    main()
