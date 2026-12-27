"""Exact finite checks for the induced grid construction and switching bounds."""

from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product


def graph(edges):
    """Represent a simple bipartite graph by a dictionary with unordered keys."""
    result = {}
    for u, v in edges:
        key = frozenset([u, v])
        assert len(key) == 2 and key not in result
        result[key] = 1
    return result


def vertices(edges):
    return frozenset().union(*edges)


def induced(edges, sites):
    return {key: weight for key, weight in edges.items() if key <= sites}


def singletons(mask):
    while mask:
        a = mask & -mask
        yield a
        mask ^= a


def partition(edges):
    """Weighted perfect matching counts after deleting a specified set of sites."""
    index = {u: 1 << i for i, u in enumerate(sorted(vertices(edges)))}
    full = (1 << len(index)) - 1
    adj = {i: 0 for i in index.values()}
    wt = {}
    for (u, v), weight in edges.items():
        i, j = index[u], index[v]
        adj[i] |= j
        adj[j] |= i
        wt[i | j] = weight

    @cache
    def solve(s):
        if not s:
            return 1
        if s.bit_count() % 2:
            return 0
        comp = step = s & -s
        while step:
            nxt = 0
            for a in singletons(step):
                nxt |= adj[a]
            step = nxt & (s ^ comp)
            comp |= step
        if comp != s:
            return solve(comp) * solve(s ^ comp)
        i = min(singletons(s), key=lambda a: (s & adj[a]).bit_count())
        return sum(wt[i | j] * solve(s ^ i ^ j) for j in singletons(s & adj[i]))

    def count(*holes):
        assert len(set(holes)) == len(holes)
        return solve(full ^ sum(index[u] for u in holes))

    return count


def ladder(m):
    """Check the weighted multi-hole bound and labeled cycle probabilities."""
    v = [(a, i) for a in range(2) for i in range(m)]
    edge = {frozenset((u, z)): 2 + ((u[1] + z[1]) % 5)
            for u, z in combinations(v, 2) if (sum(u) - sum(z)) % 2}
    count = partition(edge)
    z = count()
    for size in range(2, len(v) + 1, 2):
        for holes in combinations(v, size):
            assert count(*holes)**2 * 2**size <= z**2

    def matchings(available):
        if not available:
            yield (), 1
            return
        u = min(available)
        for w in available - {u}:
            e = frozenset([u, w])
            if e in edge:
                for rest, weight in matchings(available - e):
                    yield (e,) + rest, weight * edge[e]

    pm = list(matchings(set(v)))
    assert sum(weight for _, weight in pm) == z
    joined = {k: 0 for k in range(1, m)}
    for (a, wa), (b, wb) in product(pm, repeat=2):
        reached = {(0, 0), (1, 0)}
        while True:
            bigger = set(reached)
            for e in a + b:
                if e & reached:
                    bigger.update(e)
            if bigger == reached:
                break
            reached = bigger
        for k in {i for _, i in reached} - {0}:
            joined[k] += wa * wb
    for k, value in joined.items():
        assert 4 * count((0, 0), (1 - k % 2, k))**2 <= value


def attach(d, a, b, r):
    """Sites 0,1 are the two ports, followed by copies of the argument."""
    assert vertices(d) == set(range(len(vertices(d))))
    size = len(vertices(d))
    edges = []
    for t in range(r):
        base = 2 + t * size
        edges.extend([(0, base + a), (1, base + b)])
        edges.extend((base + u, base + v) for u, v in d)
    return graph(edges)


def path(m):
    return graph((i, i + 1) for i in range(m - 1))


def modules(r):
    w = attach(path(4), 0, 3, r)
    d = path(6)
    d.update(graph([(0, 6), (5, 7)] + [(i + 6, j + 6) for i, j in w]))
    f = attach(d, 1, 4, r + 1)
    return w, d, f


def cylinder(edges, height):
    return graph([((i, t), (j, t)) for i, j in edges for t in range(height)]
                 + [((i, t), (i, t + 1)) for i in vertices(edges) for t in range(height - 1)])


def auxiliary_window(r, length, start, width):
    d = path(4)
    layered = cylinder(attach(d, 0, 3, r), length)
    block = cylinder(d, length)
    dz = partition(block)
    rails = [(u, i) for u in range(2) for i in range(start, start + width)]
    inside = set(rails) | {v for v in vertices(layered) if v[0] > 1}
    sz = partition(induced(layered, inside))

    def site(u):
        return (3 * u[0], u[1])

    j = {}
    for u, v in combinations(rails, 2):
        weight = Q(dz(site(u), site(v)), dz())
        if u[0] == v[0] and abs(u[1] - v[1]) == 1:
            weight += Q(1, r)
        if weight:
            j[frozenset((u, v))] = weight
    jz = partition(j)
    exact = Q(sz(), dz()**r)
    assert (r - width)**width * jz() <= exact <= r**width * jz()
    for u in rails:
        for v in rails:
            if u != v:
                assert Q(sz(u, v), dz()**r) <= r**(width - 1) * jz(u, v)
        for t in set(range(length)) - set(range(start, start + width)):
            for a in (0, 3):
                rhs = sum(jz(u, z) * Q(dz(site(z), (a, t)), dz()) for z in rails if z != u)
                assert Q(sz(u, (2 + a, t)), dz()**r) <= r**(width - 1) * rhs


def reverse_exchange(r, length):
    _, d, _ = modules(r)
    star = cylinder(d, length)
    base = cylinder(path(6), length)
    sz, dz = partition(base), partition(star)
    ends = [((u, t), (v, t)) for u, v in ((0, 6), (5, 7)) for t in range(length)]

    def c(z, i, j):
        return Q(z(i, j), z()) if i != j else 0

    for u, v in combinations(sorted(vertices(base)), 2):
        pre, post = c(sz, u, v), c(dz, u, v)
        assert post <= pre + sum(c(sz, u, a) * c(dz, b, v) for a, b in ends)
        assert pre <= post + sum(c(dz, u, b) * c(sz, a, v) for a, b in ends)


def cross_section(r, n):
    w, d, f = modules(r)
    for module, pair, value in [(w, (0, 1), r), (d, (1, 4), r + 1),
                                (f, (0, 1), (r + 1)**(r + 1))]:
        z = partition(module)
        assert z() == value
        assert z(*pair) == (value if module is f else 1)
        assert all(z(*e) for e in module)

    dims = 1 + r + 2 * (r + 1) + r

    def position(t, i=None, b=None, mult=0, k=None):
        a = [0] * dims
        a[0] = t
        if i is not None:
            a[1 + i] = 1
        if b is not None:
            a[1 + r + b] = mult
        if k is not None:
            a[1 + r + 2 * (r + 1) + k] = 1
        return tuple(a)

    coords = [position(0), position(4 * n + 1)]
    edges = []
    for i in range(r):
        prev = len(coords)
        coords.append(position(0, i))
        edges.append((0, prev))
        for a in range(n):
            base = len(coords)
            left, right = 4 * a + 1, 4 * a + 4
            coords.extend([position(left, i), position(right, i)])
            for j in range(r + 1):
                b = 2 * j + a % 2
                coords.append(position(left, i, b, 2))
                coords.extend(position(t, i, b, 1) for t in range(left, right + 1))
                coords.append(position(right, i, b, 2))
                coords.extend(position(t, i, b, 3) for t in [left, right])
                for k in range(r):
                    coords.extend(position(t, i, b, 3, k) for t in range(left, right + 1))
            edges.append((prev, base))
            edges.extend((base + x, base + y) for x, y in f)
            prev = base + 1
        leaf = len(coords)
        coords.append(position(4 * n + 1, i))
        edges.extend([(prev, leaf), (leaf, 1)])
    assert len(set(coords)) == len(coords)
    grid = {}
    indices = {s: k for k, s in enumerate(coords)}
    for s, index in indices.items():
        for k in range(dims):
            v = s[:k] + (s[k] + 1,) + s[k + 1:]
            if v in indices:
                grid[frozenset([index, indices[v]])] = 1
    assert grid == graph(edges)
    return grid, coords


def check_static():
    for r in (2, 3):
        for n in (2, 4):
            _, coords = cross_section(r, n)
            assert len(coords) == 2 + 2 * r + r * n * (2 + (r + 1) * (8 + 4 * r))
    grid, coords = cross_section(2, 2)
    z = partition(grid)
    expected = 2 * 27**4
    assert z() == expected
    assert all(z(*e) > 0 for e in grid)
    sites = list(range(0, len(coords), 3))
    for x, y in combinations(sites, 2):
        assert (z(x, y) > 0) == bool((sum(coords[x]) - sum(coords[y])) % 2)


        assert z(x, y) <= expected
        if z(x, y):
            assert z(x, y) * 2 * 27**2 >= expected


def check_cycle_ratios():
    # The path count inside a copy after suppressing the degree-two sites.
    for r in range(2, 12):
        cycle = path(8)
        cycle[frozenset([0, 7])] = 1
        cycle[frozenset([6, 7])] = r
        z = partition(cycle)
        assert z() == r + 1 and z(1, 4) == 1
        for i, j in combinations(range(8), 2):
            p0 = z(i, j)
            p1 = 0 if {i, j} & {1, 4} else z(i, j, 1, 4)
            assert max(p0, p1) <= r
            inactive = Q(p0, r + 1)
            active = (r * inactive + p1) / (r + 1)
            assert ((r - 1) * inactive + active) / r <= 1


def star_transfer():
    for r in range(2, 9):
        center = 1 << r
        charge = lambda a, center=center: (a % center).bit_count() - int(bool(a & center))
        for q in range(-1, r + 1):
            group = [a for a in range(2 * center) if charge(a) == q]
            for a in group:
                plus = [b for b in group if a != b and (a & b) == a and (a ^ b).bit_count() == 2]
                minus = [b for b in group if a != b and (a & b) == b and (a ^ b).bit_count() == 2]
                assert len(plus) == (0 if a & center else r - q)
                assert len(minus) == (q + 1 if a & center else 0)
                assert (q + 1) * (r - q) <= r * (1 + abs(q))


if __name__ == "__main__":
    for m in range(2, 6):
        ladder(m)
    for r in (2, 3, 4):
        for width in range(1, min(r, 3) + 1):
            auxiliary_window(r, 4, 0, width)
            auxiliary_window(r, 4, 1, width)
    for length in (2, 4):
        reverse_exchange(2, length)
    check_static()
    check_cycle_ratios()
    star_transfer()
    print("Induced grid checks passed.")
