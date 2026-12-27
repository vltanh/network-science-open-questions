"""Direct enumeration for the clique encoding and balanced cubic rounding."""

from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, permutations, product
from random import Random

from encoding import board, contacts, cut, first_graph, grid, route


def graphs(n):
    pairs = tuple(combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        yield {e for j, e in enumerate(pairs) if mask >> j & 1}


def cliques(n, h, edges):
    return {s for s in combinations(range(n), h)
            if all(e in edges for e in combinations(s, 2))}


def assignments(m, k):
    """All balanced label vectors of length m."""
    left = [m//k]*k
    buf = [0]*m

    def extend(t):
        if t == m:
            yield tuple(buf)
            return
        for i in range(k):
            if left[i]:
                left[i] -= 1
                buf[t] = i
                yield from extend(t+1)
                left[i] += 1
    return extend(0)


def wire(pi, d, z):
    return sum(z[a//d] != z[b//d] for a, b in enumerate(pi))


def distance(x, y):
    return sum(a != b for a, b in zip(x, y))


def classification(n, h, k, graph, parts):
    edges, x, tri = board(n, h, k, graph)
    stop = n*k
    assert all(0 <= u < v < len(x) for u, v in edges)
    assert len(x) == 16*stop
    for i in range(k):
        hub = stop + 15*n*i
        assert all(tuple(sorted((v, hub))) in edges
                   for v, a in enumerate(x) if a == i and v != hub)
    want = {route(n, h, k, x, s) for s in cliques(n, h, graph)}
    start = cut(edges, x)
    pi = contacts(len(x), edges, tri)
    assert sorted(pi) == list(range(len(pi)))
    initial = wire(pi, len(x)+1, x)
    assert initial == 2*start+2
    for y in want:
        assert Counter(x) == Counter(y) and cut(edges, y) == start-1
        if k >= 3:
            assert wire(pi, len(x)+1, y) == initial-1
        assert all(sum(i == a != b for a, b in zip(x, y)) == h for i in range(k))
        for p in permutations(range(k)):
            other = tuple(p[b] for b in y)
            assert distance(x, other) == k*h if other == y else distance(x, other) > k*h
    # All balanced assignments with the anchors fixed. Count incident
    # edges directly, grouping contributions to the same label.
    losses = [[0]*k for _ in range(stop)]
    for u, v in edges:
        if u < stop <= v:
            for j in range(k):
                losses[u][j] += (j != x[v])
    winners = set()
    for part in parts:
        cost = cut(graph, part) + sum(row[j] for j, row in zip(part, losses))
        if cost <= start:
            y = part + x[stop:]
            assert cost == start-(x != y)
            if x != y:
                winners.add(y)
    assert winners == want


def perturb(random, n, h, k, graph):
    edges, x, tri = board(n, h, k, graph)
    base = cut(edges, x)
    possible = [x, *(route(n, h, k, x, s) for s in cliques(n, h, graph))]
    adj = [set() for _ in x]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    for _ in range(8):
        y = list(random.choice(possible))
        for _ in range(random.randint(1, 2*n*k)):
            u, v = random.sample(range(len(x)), 2)
            y[u], y[v] = y[v], y[u]
        anchors = Counter(zip(x[n*k:], y[n*k:]))
        if any(a != b and t > 8*n for (a, b), t in anchors.items()):
            continue
        loss = distance(x[n*k:], y[n*k:])
        errors = sum(i != j and (j != (i+1) % k or (i != 0 and v % n >= h))
                     for v, (i, j) in enumerate(zip(x[:n*k], y[:n*k])))
        gain = 2*(base-cut(edges, y))
        assert gain <= 2-4*errors-max(n, 9*n-loss)*loss
        fee = sum(y[u] != y[v] for u, v in zip(tri, tri[1:]+tri[:1]))
        if gain+2 >= fee:
            assert tuple(y) in possible
        moved = [u for u, i in enumerate(x) if y[u] != i]
        unilateral = sum((x[v] == y[u]) - (x[v] == x[u])
                         for u in moved for v in adj[u])
        change = sum((y[u] == y[v]) + (x[u] == x[v])
                     - (y[u] == x[v]) - (x[u] == y[v])
                     for u, v in edges if x[u] != y[u] and x[v] != y[v])
        assert gain == 2*(unilateral + change)


def cubic(random, m, k, d, pi):
    width = 10*(d+1)
    q = 2*width**2
    edges = list(grid(m, d, pi))
    adj = [set() for _ in range(m*q)]

    def color(v):
        i, j = divmod((v % q)//2, width)
        return (i+j+v) % 2

    for u, v in edges:
        assert v not in adj[u] and color(u) != color(v)
        adj[u].add(v)
        adj[v].add(u)
    assert all(len(a) == 3 for a in adj)
    for i in range(m):
        seen = {i*q}
        stack = list(seen)
        while stack:
            for v in adj[stack.pop()]:
                if v//q == i and v not in seen:
                    stack.append(v)
                    seen.add(v)
        assert len(seen) == q
    rounds = list(assignments(m, k))
    for z in rounds:
        x = [b for b in z for _ in range(q)]
        assert cut(edges, x) == wire(pi, d, z)
        assert all(sum(x[u] != x[v] for v in adj[u]) <= 1 for u in range(m*q))
    x = [b for b in rounds[0] for _ in range(q)]
    if (m, d, pi) == (2, 1, (1, 0)):
        border = [tuple(sorted((a, b))) for a, b in edges if x[a] != x[b]]
        u, v = border[0][0], border[1][1]
        y = x.copy()
        y[u], y[v] = y[v], y[u]
        assert v not in adj[u] and cut(edges, y) == 4
        assert all(wire(pi, d, z) == 2 for z in rounds)
    for rep in range(4):
        y = x.copy()
        if rep == 0:
            random.shuffle(y)
        else:
            for _ in range(rep):
                i, j = random.sample(range(m*q), 2)
                y[i], y[j] = y[j], y[i]
        present = [set(y[i*q:(i+1)*q]) for i in range(m)]
        if all(len(s) == 1 for s in present):
            continue
        supported = [wire(pi, d, z) for z in rounds
                     if all(b in s for b, s in zip(z, present))]
        assert supported and min(supported)+2 <= cut(edges, y)


def formulas(exhaustive):
    literals = list(product(range(2), range(2)))
    clauses = list(product(literals, repeat=3))
    expose = [((v, 1), (v, 0), (v, 1)) for v in range(2)]
    for rest in product(clauses, repeat=2 if exhaustive else 1):
        f = expose + list(rest)
        graph = first_graph(f)
        images = []
        for x in product((0, 1), repeat=2):
            if all(any(x[v] == b for v, b in c) for c in f):
                images.append(tuple(3*i+next(j for j, (v, b) in enumerate(c) if x[v] == b)
                                    for i, c in enumerate(f)))
        found = {s for s in product(*(range(3*i, 3*i+3) for i in range(len(f))))
                 if all(e in graph for e in combinations(s, 2))}
        assert len(images) == len(found) and set(images) == found


def run(exhaustive):
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    random = Random(19700301)
    for n, k in [(3, 2), (3, 3), (4, 2)] + ([(4, 3), (5, 2)] if exhaustive else []):
        parts = list(assignments(n*k, k))
        for graph in graphs(n):
            for h in range(3, n+1):
                classification(n, h, k, graph, parts)
    # At h=2, sending a single mover from every block can tie.
    edges, x, _ = board(3, 2, 3, set())
    y = route(3, 1, 3, x, [0])
    assert distance(x, y) == 3 and cut(edges, x) == cut(edges, y)
    for n in range(3, 9):
        for k in range(3, 6):
            graph = {e for e in combinations(range(n), 2) if random.randrange(4)}
            perturb(random, n, random.randint(3, n), k, graph)
    print("Clique, distance, penalty and gain checks passed.", flush=True)
    for m, k, d in [(2, 2, 0), (2, 2, 1), (2, 2, 2), (3, 3, 1), (4, 2, 1)]:
        for pi in permutations(range(m*d)):
            cubic(random, m, k, d, pi)
    for m, k, d in [(4, 2, 3), (6, 3, 2)]:
        cubic(random, m, k, d, random.sample(range(m*d), m*d))
    print("Cubic simulation, supported rounding and sharpness checks passed.", flush=True)
    formulas(exhaustive)
    print("First true position counts agree with direct truth tables.")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--exhaustive", action="store_true")
    run(parser.parse_args().exhaustive)
