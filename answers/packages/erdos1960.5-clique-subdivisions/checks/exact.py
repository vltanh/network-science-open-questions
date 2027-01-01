"""Exhaustive finite checks for the core, pairing, pivotal bias and moments."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial, prod


def adjacency(n, edges):
    graph = [set() for _ in range(n)]
    for v, w in edges:
        graph[v].add(w)
        graph[w].add(v)
    return graph


def peel(graph):
    alive = set(range(len(graph)))
    while True:
        new = {v for v in alive if len(graph[v] & alive) >= 2}
        if new == alive:
            return frozenset(new)
        alive = new


def core_by_union(graph):
    out = set()
    for k in range(3, len(graph) + 1):
        for subset in combinations(range(len(graph)), k):
            vertices = set(subset)
            if all(len(graph[v] & vertices) >= 2 for v in vertices):
                out.update(vertices)
    return frozenset(out)


def topological_five(graph):
    """On at most six vertices at most one edge can be subdivided."""
    assert len(graph) <= 6
    for roots in combinations(range(len(graph)), 5):
        absent = [(v, w) for v, w in combinations(roots, 2) if w not in graph[v]]
        if not absent:
            return True
        if len(absent) == 1:
            v, w = absent[0]
            if (graph[v] & graph[w]).difference(roots):
                return True
    return False


def pivotal_support(graph, vertices, d):
    """Full chains at high vertices and loops at their cubic neighbours."""
    degree = {v: len(graph[v] & vertices) for v in vertices}
    roots = {v for v in vertices if degree[v] >= d}
    assert max(degree.values(), default=0) <= d

    def chain(v, w):
        path = [v, w]
        while degree[w] == 2:
            v, w = w, next(iter((graph[w] & vertices) - {v}))
            path.append(w)
        return path

    def links(path):
        return {tuple(sorted(edge)) for edge in zip(path, path[1:])}

    out = set()
    for root in roots:
        for neighbour in graph[root] & vertices:
            path = chain(root, neighbour)
            out.update(links(path))
            x = path[-1]
            if degree[x] == 3:
                for y in graph[x] & vertices:
                    loop = chain(x, y)
                    if loop[-1] == x:
                        out.update(links(loop))
    return out


def graph_counts(n):
    space = list(combinations(range(n), 2))
    eligible = defaultdict(set)
    counts = defaultdict(Counter)
    simple_degrees = Counter()
    degrees = []
    subdivision = []
    support4 = []
    surplus = []
    moments = defaultdict(Counter)
    for mask in range(1 << len(space)):
        edges = frozenset(e for i, e in enumerate(space) if mask >> i & 1)
        graph = adjacency(n, edges)
        vertices = peel(graph)
        if n <= 5:
            assert vertices == core_by_union(graph)
        inside = frozenset((v, w) for v, w in edges if v in vertices and w in vertices)
        key = (vertices, len(inside))
        if inside == edges:
            eligible[key].add(inside)
        counts[key, len(edges)][inside] += 1
        simple_degrees[tuple(map(len, graph))] += 1
        deg = tuple(len(neighbours & vertices) if v in vertices else 0
                    for v, neighbours in enumerate(graph))
        degrees.append(deg)
        x = len(inside) - len(vertices)
        surplus.append(x)
        branch_reach = {v for v in vertices if deg[v] >= 3}
        frontier = list(branch_reach)
        while frontier:
            for v in (graph[frontier.pop()] & vertices) - branch_reach:
                branch_reach.add(v)
                frontier.append(v)
        complex_edges = {edge for edge in inside if edge[0] in branch_reach}
        assert len(complex_edges) == x + len(branch_reach)
        for limit in (1, 2, 4, n * n):
            y = min(x, limit)
            moments[limit, len(edges)][y] += 1
        has = topological_five(graph)
        subdivision.append(has)
        assert not has or sum(k >= 4 for k in deg) >= 5
        support4.append(pivotal_support(graph, vertices, 4) if max(deg) <= 4 else None)
        for i, edge in enumerate(space):
            if edge not in edges:
                continue
            prev = mask ^ (1 << i)
            assert x - surplus[prev] == int(edge in complex_edges)
            assert all(a <= b for a, b in zip(degrees[prev], deg))
            assert not subdivision[prev] or has
            if support4[mask] is not None and sum(k >= 4 for k in degrees[prev]) < deg.count(4):
                assert edge in support4[mask]

    for (limit, m), freq in moments.items():
        if not m:
            continue
        past = moments[limit, m - 1]
        old_mean = Fraction(sum(x * f for x, f in past.items()), past.total())
        mean = Fraction(sum(x * f for x, f in freq.items()), freq.total())
        second = Fraction(sum(x**2 * f for x, f in freq.items()), freq.total())
        assert second - mean**2 <= m * (mean - old_mean)

    for (key, _), freq in counts.items():
        assert set(freq) == eligible[key] and len(set(freq.values())) == 1
    if n == 6:
        # The octahedral graph passes the degree test but lacks the subdivision.
        missing = {(0, 1), (2, 3), (4, 5)}
        octahedron = sum(1 << i for i, edge in enumerate(space) if edge not in missing)
        assert degrees[octahedron] == (4,) * 6 and not subdivision[octahedron]
        check_arrivals(space, degrees)
    return simple_degrees


def check_arrivals(space, degrees):
    """Compare forward counts of first hits with pivotal deletion counts."""
    size = len(space)
    for d, b in [(3, 4), (4, 1), (4, 5)]:
        passes = [sum(k >= d for k in profile) >= b for profile in degrees]
        # Number of orders of the prefix with no success through this set.
        unhit = [0] * len(degrees)
        unhit[0] = 1
        forward, reverse = Counter(), Counter()
        for mask in range(1, len(degrees)):
            m = mask.bit_count()
            predecessors = [mask ^ (1 << i) for i in range(size) if mask >> i & 1]
            total = sum(unhit[prev] for prev in predecessors)
            if not passes[mask]:
                unhit[mask] = total
                continue
            key = (m, tuple(sorted(degrees[mask])))
            forward[key] += total * factorial(size - m)
            pivots = sum(not passes[prev] for prev in predecessors)
            reverse[key] += pivots * factorial(m - 1) * factorial(size - m)
        assert forward == reverse and sum(forward.values()) == factorial(size)


def cubic_loop():
    # The loop at vertex 1 may be pivotal for the degree of vertex 0.
    edges = [(0, 1), (1, 2), (2, 3), (1, 3), (0, 4), (0, 5), (0, 6),
             (4, 5), (5, 6)]
    graph = adjacency(7, edges)
    assert len(graph[0] & peel(graph)) == 4
    assert (2, 3) in pivotal_support(graph, peel(graph), 4)
    edges.remove((2, 3))
    graph = adjacency(7, edges)
    assert len(graph[0] & peel(graph)) == 3


def matchings(items):
    if not items:
        yield ()
        return
    for i in range(1, len(items)):
        for tail in matchings(items[1:i] + items[i + 1:]):
            yield ((items[0], items[i]),) + tail


def pairing_check(deg, simple_counts):
    labels = tuple(v for v, d in enumerate(deg) for _ in range(d))
    stubs = tuple(range(len(labels)))
    branch = [i for i in stubs if deg[labels[i]] > 2]
    other = {}
    for v, d in enumerate(deg):
        if d == 2:
            x, y = (i for i in stubs if labels[i] == v)
            other[x], other[y] = y, x
    count = Counter()
    simple = 0
    for pairs in matchings(stubs):
        edges = {tuple(sorted((labels[x], labels[y]))) for x, y in pairs}
        if len(edges) == len(pairs) and all(x != y for x, y in edges):
            simple += 1
        mate = dict(pairs)
        mate.update((y, x) for x, y in pairs)
        used = set()
        kernel, internal = [], []
        for x in branch:
            if x in used:
                continue
            y, j = mate[x], 0
            while y in other:
                y = mate[other[y]]
                j += 1
            assert y > x and y not in used
            kernel.append((x, y))
            internal.append(j)
            used.add(y)
        count[tuple(kernel), tuple(internal)] += 1
    assert simple == simple_counts[deg] * prod(factorial(d) for d in deg)
    z = deg.count(2)
    q = len(branch) // 2
    unused = sum((z - sum(parts)) * f for (_, parts), f in count.items())
    assert (len(branch) + 1) * unused == z * count.total()
    # Count the labels, orientations and arbitrary pairing of unused cycle stubs.
    for (_, parts), multiplicity in count.items():
        j = sum(parts)
        expected = comb(z, j) * factorial(j) * 2**j * prod(range(1, 2 * (z-j), 2))
        assert multiplicity == expected
    assert len(count) == prod(range(1, 2*q, 2)) * sum(
        comb(q + j - 1, j) for j in range(z + 1)
    )
    for j in range(z + 1):
        compositions = [parts for _, parts in count if sum(parts) == j]
        avg = Fraction(sum(parts[0] * (parts[0]-1) for parts in compositions),
                       len(compositions))
        assert avg == Fraction(2 * j * (j-1), q * (q+1))


def degree_weights(s, cutoff):
    # j ranges from 0 through the largest allowed degree surplus.
    coeff = [Fraction(2, factorial(j+2)) for j in range(cutoff + 1)]
    values = range(cutoff + 1)
    weight = Counter()
    moments = Counter()
    for x in product(values, repeat=s):
        t = sum(x)
        z = prod(coeff[j] for j in x)
        weight[t] += z
        if t < s:
            for d in values:
                n = sum(j >= d for j in x)
                for a in range(n+1):
                    moments[t, d, a] += z * comb(n, a)
    for u in range(s):
        assert (s-u) * weight[u] <= 3 * (u+1) * weight[u+1]
        rho = Fraction(3*u, s-u)
        for j in range(u+1):
            assert weight[u-j] <= rho**j * weight[u]
        for d in values:
            tail = sum(coeff[j] * rho**j for j in range(d, cutoff+1))
            for a in range(s+1):
                assert moments[u, d, a] <= comb(s, a) * tail**a * weight[u]


def conditioning(s, cutoff):
    """Compare the degree law and Poisson weights after fixing both totals."""
    theta, z = Fraction(7, 3), Fraction(2, 5)
    values = range(cutoff + 1)
    coeff = [Fraction(2, factorial(i + 2)) for i in values]
    rates = [theta * c * z**i for i, c in enumerate(coeff)]
    degree_mass = Counter()
    for x in product(values, repeat=s):
        u = sum(x)
        if u <= s:
            degree_mass[u, tuple(x.count(i) for i in values[2:])] += prod(coeff[i] for i in x)
    poisson_mass = Counter()
    for high in product(range(s + 1), repeat=cutoff - 1):
        excess = sum(i * v for i, v in enumerate(high, start=2))
        for u in range(s + 1):
            low = (s - u + excess - sum(high), u - excess)
            if min(low) < 0:
                continue
            y = low + high
            weight = prod(a**v / factorial(v) for a, v in zip(rates, y))
            poisson_mass[u, high] = factorial(s) * weight / (theta**s * z**u)
    assert poisson_mass == degree_mass


def poisson_modes():
    for denominator in (1, 3, 7):
        for numerator in range(1, 50):
            a = Fraction(numerator, denominator)
            j = int(a)
            peak = a**j / factorial(j)
            for k in range(-3, 70):
                mass = 0 if k < 0 else a**k / factorial(k)
                assert 0 <= 1 - mass / peak <= ((k - a)**2 + 1) / a


def truncated_inversion():
    for n in range(45):
        for j in range(n+3):
            partial = 0
            for i in range(n+3):
                term = comb(j+i, j) * comb(n, j+i)
                assert abs(partial - int(n == j)) <= term
                partial += (-1)**i * term


def marked_probability():
    # Integer edge labels. The last time is label 3. Label 4 lies beyond it.
    d = 4
    sizes = [0, 4, 5, 7]
    events = Counter()
    for labels in product(range(1, 5), repeat=sizes[-1]):
        if sum(t <= 3 for t in labels) != d:
            continue
        for i in range(1, 4):
            if sum(t <= i for t in labels[:sizes[i]]) == d:
                events[i] += 1
                break
    for i in range(1, 4):
        assert events[i] == comb(sizes[i], d)*i**d - comb(sizes[i-1], d)*(i-1)**d


def main():
    if not __debug__:
        raise RuntimeError("This check requires Python assertions.")
    counts = {n: graph_counts(n) for n in range(3, 7)}
    cubic_loop()
    for degrees in [(3, 3, 2, 2), (3, 3, 3, 3), (4, 3, 3, 2, 2),
                    (4, 4, 2, 2, 2), (3, 3, 2, 2, 2, 2)]:
        pairing_check(degrees, counts[len(degrees)])
    for s in range(1, 7):
        for cutoff in range(1, 5):
            degree_weights(s, cutoff)
            conditioning(s, cutoff)
    poisson_modes()
    truncated_inversion()
    marked_probability()
    print("Core and surplus checks, pairings, degree laws, first appearances and inversion passed.")


if __name__ == "__main__":
    main()
