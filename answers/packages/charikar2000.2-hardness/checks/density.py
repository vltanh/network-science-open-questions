"""Exact checks for forced bisections, signed switches and independent twins."""

from itertools import combinations, permutations, product


def subsets(items):
    items = tuple(items)
    for k in range(len(items) + 1):
        yield from map(frozenset, combinations(items, k))


def build(n, h):
    """Store the undirected output as the two symmetric adjacency lists."""
    width = 2 * n * (n + 1)
    blocks = [set(range(i * width, (i + 1) * width)) for i in range(n)]
    graph = [set(range(n * width)) - block for block in blocks for x in block]

    def port(u, v, sign):
        return u * width + 2 * v + sign

    for u, v in h:
        for sign in (0, 1):
            x, y = port(u, v, sign), port(v, u, sign)
            graph[x].remove(y)
            graph[y].remove(x)
        for s, t in [(u, v), (v, u)]:
            x, y = port(s, t, 0), port(s, t, 1)
            assert x not in graph[y] and y not in graph[x]
            graph[x].add(y)
            graph[y].add(x)

    for x, neighbors in enumerate(graph):
        assert len(neighbors) == (n - 1) * width
        assert x not in neighbors
        assert all(x in graph[y] for y in neighbors)
    return graph, blocks


def bisections(n, h, graph, blocks):
    m = len(graph) // 2
    for cut in combinations(range(n), n // 2):
        side = set.union(*(blocks[i] for i in cut))
        arcs = sum(len(graph[v] - side) for v in side)
        cost = sum((u in cut) != (v in cut) for u, v in h)
        assert m * m - arcs == 2 * cost


def all_scores(graph, classes):
    """Assign each twin class to left, right and discarded in all multiplicities."""
    reps = [min(group) for group in classes]
    for group, u in zip(classes, reps):
        assert all(graph[v] == graph[u] for v in group)
        assert not (graph[u] & set(group))
    arcs = [(i, j) for i, u in enumerate(reps)
            for j, v in enumerate(reps) if v in graph[u]]
    choices = [[(s, t) for s in range(size + 1) for t in range(size + 1 - s)]
               for size in map(len, classes)]
    for counts in product(*choices):
        left, right = zip(*counts)
        s, t = sum(left), sum(right)
        if s and t:
            e = sum(left[i] * right[j] for i, j in arcs)
            yield counts, s, t, e


def smallest(h, graph, blocks):
    m = len(graph) // 2
    groups = {}
    for u, neighbors in enumerate(graph):
        groups.setdefault(frozenset(neighbors), set()).add(u)
    classes = list(groups.values())
    expected = {tuple((len(group & side), len(group - side)) for group in classes)
                for side in blocks}
    actual = {b: set() for b in range(2)}
    for counts, s, t, e in all_scores(graph, classes):
        for b in range(2):
            if (m * e) ** 2 >= (m * m - 2 * b) ** 2 * s * t:
                actual[b].add(counts)
    for b, hits in actual.items():
        assert hits == (expected if len(h) <= b else set())


def optimum_squared(graph):
    num, den = 0, 1
    for _, s, t, e in all_scores(graph, [{v} for v in range(len(graph))]):
        if e * e * den > num * s * t:
            num, den = e * e, s * t
    return num, den


def twins(h):
    graph = [{y for x, y in h if x == v} for v in range(3)]
    doubled = [{2*y + i for y in neighbors for i in range(2)}
               for neighbors in graph for _ in range(2)]
    num, den = optimum_squared(graph)
    a, b = optimum_squared(doubled)
    assert a * den == 4 * b * num


def rounding(h):
    """Implement conditional expectations by averaging over all completions."""
    for left, right in product(subsets(range(3)), repeat=2):
        e = sum(i in left and j in right for i, j in h)
        if not e:
            continue
        s, t = len(left), len(right)

        def counts(colors):
            x = {i for i in left if colors[i]}
            y = {i for i in right if not colors[i]}
            return len(x), len(y), sum(i in x and j in y for i, j in h)

        rows = {c: counts(c) for c in product(range(2), repeat=3)}
        for i in range(3):
            def utility(color):
                part = [row for c, row in rows.items() if c[i] == color]
                value = sum(4*s*t*z - e*(t*x + s*y) for x, y, z in part)
                return value, sum(x+y for x, y, _ in part)

            choice = max(range(2), key=utility)
            rows = {c: row for c, row in rows.items() if c[i] == choice}
        (x, y, z), = rows.values()
        assert x*y and 4*z*z*s*t >= x*y*e*e


def padding():
    for a in range(1, 6):
        vertices = range(a)
        balanced = list(map(frozenset, combinations(range(2*a), a)))
        complete = set(combinations(range(2*a), 2))
        original_sides = list(subsets(vertices))
        assert {x.intersection(vertices) for x in balanced} == set(original_sides)
        for h in subsets(combinations(vertices, 2)):
            complement = complete - h
            best = max(sum((i in x) != (j in x) for i, j in h) for x in original_sides)
            cost = min(sum((i in x) != (j in x) for i, j in complement) for x in balanced)
            assert cost == a*a - best


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    padding()
    for n in (2, 4):
        for h in subsets(combinations(range(n), 2)):
            g, parts = build(n, h)
            bisections(n, h, g, parts)
            if n == 2:
                smallest(h, g, parts)
    for h in subsets(permutations(range(3), 2)):
        twins(h)
        rounding(h)
    print("Padding, regularity, exact bisection scores, disjoint thresholds, scaling and rounding passed.")
