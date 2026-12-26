"""Exact checks of graph volumes, local cells and fixed-edge averages."""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations, product
from math import comb, factorial, log, pi, prod


def pairs(n):
    return list(combinations(range(n), 2))


def graph(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def connected(adj, skip=None):
    vertices = set(range(len(adj))) - {skip}
    seen = {min(vertices)}
    todo = list(seen)
    while todo:
        fresh = (adj[todo.pop()] & vertices) - seen
        seen.update(fresh)
        todo.extend(fresh)
    return seen == vertices


def star(adj):
    return connected(adj) and all(connected(adj, i) for i in range(len(adj)))


def types(n):
    """Unlabelled representatives and orbit sizes, including disconnected graphs."""
    edges = pairs(n)
    code = {e: 1 << j for j, e in enumerate(edges)}
    seen = set()
    orders = list(permutations(range(n)))
    for mask in range(1 << len(edges)):
        if mask in seen:
            continue
        sub = [e for e in edges if code[e] & mask]
        orbit = {
            sum(code[tuple(sorted((p[i], p[j])))] for i, j in sub)
            for p in orders
        }
        seen.update(orbit)
        yield sub, len(orbit)


def assignments(adj, mesh, roots):
    """Integer coordinates subject to the edge difference bound."""
    n = len(adj)
    values = [None] * n

    def visit(left):
        if not left:
            yield tuple(values)
            return
        i = max(left, key=lambda j: len(adj[j] - left))
        fixed = [values[j] for j in adj[i] - left]
        assert fixed
        for values[i] in range(max(fixed) - mesh, min(fixed) + mesh + 1):
            yield from visit(left - {i})

    for values[0] in roots:
        yield from visit(set(range(1, n)))


def ehrhart(adj):
    """Top coefficient by finite differences of pinned lattice counts."""
    d = len(adj) - 1
    return Q(sum((-1) ** (d - j) * comb(d, j)
                 * sum(1 for _ in assignments(adj, j, [0]))
                 for j in range(d + 1)), factorial(d))


@cache
def extensions(pred):
    """Number of orders in one component, by successive choice of a minimum."""
    @cache
    def visit(mask):
        if not mask:
            return 1
        return sum(visit(mask ^ (1 << j)) for j, p in enumerate(pred)
                   if mask & (1 << j) and not mask & p)
    return visit((1 << len(pred)) - 1)


def local_orders(n, arrows):
    """Return n! times the product of order fractions, and the largest block."""
    parts = [{i} for i in range(n)]
    for u, v in arrows:
        if parts[u] is not parts[v]:
            merged = parts[u] | parts[v]
            for j in merged:
                parts[j] = merged
    weight = factorial(n)
    for i, part in enumerate(parts):
        if i != min(part):
            continue
        loc = {v: j for j, v in enumerate(sorted(part))}
        pred = [0] * len(part)
        for u, v in arrows:
            if v in part:
                pred[loc[v]] |= 1 << loc[u]
        weight, rem = divmod(weight, factorial(len(part)))
        assert rem == 0
        weight *= extensions(tuple(pred))
    return weight, max(map(len, parts))


def boundary(edges, heights, mesh):
    return [(u, v) if heights[u] > heights[v] else (v, u)
            for u, v in edges if abs(heights[u] - heights[v]) == mesh]


def cells(adj, edges, mesh, volume):
    n = len(adj)
    histogram = Counter()
    sizes = Counter()
    for a in assignments(adj, mesh, range(mesh)):
        weight, size = local_orders(n, boundary(edges, a, mesh))
        h = tuple(sum(v % mesh == j for v in a) for j in range(mesh))
        histogram[h] += weight
        sizes[size] += weight
    words = Counter(tuple(w.count(j) for j in range(mesh))
                    for w in product(range(mesh), repeat=n))
    assert histogram == {h: factorial(n) * volume * count for h, count in words.items()}
    total = factorial(n) * mesh ** n
    for r in range(1, n + 1):
        retained = Q(sum(v for s, v in sizes.items() if s <= r), total)
        loss = sum(m for h, m in words.items() if max(h) > r)
        assert 0 <= 1 - retained / volume <= Q(loss, mesh ** n)
        if len(edges) == comb(n, 2):
            cuts = sum(m * sum(t if t <= r else 1 for t in h)
                       for h, m in words.items())
            assert retained == Q(cuts, mesh ** n) <= mesh * r


@cache
def shapes(n):
    """Each binary word with a fixed initial minimum determines a Ferrers shape."""
    return [tuple((i, j) for i in range(n) for j in range(i + 1, n)
                  if word[i] == 0 and word[j] == 1)
            for rest in product((0, 1), repeat=n - 1)
            for word in [(0,) + rest]]


def ferrers(adj):
    n = len(adj)
    orders = list(permutations(range(n)))
    return Q(sum(all(p[i] not in adj[p[j]] for i, j in shape)
                 for shape in shapes(n) for p in orders), factorial(n))


def clipped_gap(z, sign, d, n):
    """Mean positive part of z minus sign times a Beta(d,n+1-d) spacing."""
    clip = lambda y: max(Q(0), min(Q(1), y))
    a, b = (Q(0), clip(z)) if sign == 1 else (clip(-z), Q(1))

    def anti(t):
        return sum((-1) ** j * comb(n - d, j) *
                   (z * t ** (d + j) / (d + j)
                    - sign * t ** (d + j + 1) / (d + j + 1))
                   for j in range(n - d + 1))

    return (anti(b) - anti(a)) * d * comb(n, d)


def vessel_by_span(adj, edges, width):
    """Integrate the translation interval by the ordered uniform spacing law."""
    n = len(adj)
    total = Q(0)
    for h in assignments(adj, 1, [0]):
        arrows = boundary(edges, h, 1)
        for rank in permutations(range(n)):
            if not all(rank[u] < rank[v] for u, v in arrows):
                continue
            low, *_, high = sorted(range(n), key=lambda i: (h[i], rank[i]))
            delta = rank[high] - rank[low]
            total += clipped_gap(width - h[high] + h[low],
                                 1 if delta > 0 else -1, abs(delta), n)
    return total / factorial(n)


def vessel_by_cells(n, edges, width, mesh):
    """Unsigned integral directly in the vessel, with unit rod length."""
    m = int(width)
    d = width - m
    choices = [(h, part, j, piece / mesh) for h in range(m + 1)
               for part, piece in enumerate((d, 1 - d))
               if piece and (part == 0 or h < m) for j in range(mesh)]
    total = Q(0)
    for config in product(choices, repeat=n):
        arrows = []
        for i, j in edges:
            if config[i][0] < config[j][0]:
                i, j = j, i
            gap = config[i][0] - config[j][0]
            if gap >= 2 or (gap == 1 and config[i][1:3] > config[j][1:3]):
                break
            if gap == 1 and config[i][1:3] == config[j][1:3]:
                arrows.append((i, j))
        else:
            total += prod(c[3] for c in config) * local_orders(n, arrows)[0]
    return total / factorial(n)


def poly_product(a, b):
    coeff = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            coeff[i + j] += x * y
    return coeff


def path_density(length, start):
    """Coefficients on the open interval (start,start+1) by inclusion-exclusion."""
    return [Q(comb(length - 1, i) *
              sum((-1) ** j * comb(length, j) * (length - 2 * j) ** (length - 1 - i)
                  for j in range((start + length) // 2 + 1)),
              2 ** length * factorial(length - 1))
            for i in range(length)]


def parallel_integral(lengths):
    total = Q(0)
    for x in range(min(lengths)):
        p = [Q(1)]
        for length in lengths:
            p = poly_product(p, path_density(length, x))
        total += sum(c * ((x + 1) ** i - x ** i) / i for i, c in enumerate(p, 1))
    return total * 2 ** (sum(lengths) + 1)


def parallel_graph(lengths):
    n = 2
    edges = []
    for length in lengths:
        path = [0] + list(range(n, n + length - 1)) + [1]
        n += length - 1
        edges.extend(zip(path, path[1:]))
    return graph(n, edges), edges


def missing_graphs():
    for n in (8, 9, 10):
        r = n - 3
        for missing, prediction in (
            ({(0, i) for i in range(1, r + 1)}, n + Q(2 * r, n - r)),
            ({tuple(sorted((i, (i + 1) % r))) for i in range(r)},
             n + Q(2 * r, n - 1) + Q(4 * r, (n - 1) * (n - 2))
             + Q(2 * r, (n - 1) * (n - 2) * (n - 3))),
        ):
            edges = sorted(set(pairs(n)) - missing)
            adj = graph(n, edges)
            assert star(adj)
            count = sum(local_orders(n, boundary(edges, h, 1))[0]
                        for h in assignments(adj, 1, [0]))
            assert Q(count, factorial(n)) == prediction


def stars(n):
    edges_total = comb(n, 2)
    averages = Counter()
    signed = Counter()
    for edges, orbit in types(n):
        adj = graph(n, edges)
        k = len(edges)
        binary = ferrers(adj)
        averages[k] += orbit * binary
        if not star(adj):
            continue
        volume = ehrhart(adj)
        signed[(-1) ** k * volume] += orbit
        assert n <= volume <= 2 ** (n - 1)
        assert binary <= volume / n
        diam2 = all(j in adj[i] or adj[i] & adj[j] for i, j in pairs(n))
        assert (binary == volume / n) == diam2
        for mesh in ((1, 2, 3) if n <= 4 else (1, 2)):
            cells(adj, edges, mesh, volume)
        if n <= 4:
            for width in (Q(1, 2), Q(3, 2), Q(2), Q(7, 3)):
                exact = vessel_by_span(adj, edges, width)
                assert exact == vessel_by_cells(n, edges, width, 1)
                assert exact == vessel_by_cells(n, edges, width, 2)
                assert 0 < exact <= width * volume
    for k, value in averages.items():
        predicted = sum(comb(edges_total - len(shape), k) for shape in shapes(n))
        assert value == predicted
    assert sum(x * m for x, m in signed.items()) == -n * factorial(n - 2)
    if n == 4:
        assert signed == {Q(16, 3): 3, Q(-14, 3): 6, Q(4): 1}
    if n == 5:
        table = {Q(-115, 12): 12, Q(49, 6): 60, Q(8): 10, Q(-29, 4): 60,
                 Q(-41, 6): 30, Q(-15, 2): 10, Q(6): 15, Q(19, 3): 30,
                 Q(-11, 2): 10, Q(5): 1}
        assert signed == table, signed
    print(f"Enumeration, histogram and Ferrers tests passed at n={n}", flush=True)


def paths():
    for lengths in [(1, 2, 2), (2, 2, 2), (1, 3, 4), (2, 2, 4),
                    (2, 3, 3), (1, 2, 2, 3), (2, 2, 2, 2)]:
        adj, edges = parallel_graph(lengths)
        n = len(adj)
        assert star(adj)
        tree_count = sum(connected(graph(n, sub)) for sub in combinations(edges, n - 1))
        assert tree_count == sum(prod(lengths) // a for a in lengths)
        assert ehrhart(adj) == parallel_integral(lengths)
    print("Parallel-path integrals and tree polynomials passed", flush=True)


def sinc_test():
    """The exact rational central density is converted to float only for the log."""
    for a in (32, 64, 128, 256):
        central = Q(sum((-1) ** j * comb(a, j) * (a - 2 * j) ** (a - 1)
                        for j in range(a // 2 + 1)), 2 ** a * factorial(a - 1))
        second = a ** 2 * (log(central) - 0.5 * log(3 / (2 * pi * a)) + 3 / (20 * a))
        assert abs(second + 4 / 175) < 0.04 / a
        print(f"Scaled log-density correction at a={a}: {second:.9f}")


if __name__ == "__main__":
    for order in range(2, 7):
        stars(order)
    paths()
    missing_graphs()
    print("Equal-edge examples passed", flush=True)
    sinc_test()
