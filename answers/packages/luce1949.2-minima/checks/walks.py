"""Check the spread criteria against integer powers of labeled graphs."""

from itertools import combinations, permutations, product
from math import prod
from random import Random


def powers(v, missing, n):
    """Multiply each column by the adjacency matrix using omitted neighbors."""
    omit = [{i} for i in range(v)]
    for i, j in missing:
        assert i != j and j not in omit[i]
        omit[i].add(j)
        omit[j].add(i)
    for i in range(v):
        col = [int(x == i) for x in range(v)]
        for _ in range(n):
            total = sum(col)
            col = [total - sum(col[y] for y in row) for row in omit]
        yield col


def background(v, m, n):
    u = {(p, q): 0 for p, q in product((1, 2), repeat=2)}
    for t in range(n):
        u = {(p, q): (v - 2*m)*u[1, q] + 2*m*u[2, q] - p*u[p, q] + (-q)**t
             for p, q in u}
    return u


def benchmark(v, m, n):
    return background(v, m, n)[2, 2] - 2**(n - 1)


def all_shapes(m):
    """Include every edge set up to relabeling by numbering endpoints on first use."""
    level = {()}
    for _ in range(m):
        following = set()
        for edges in level:
            k = max((y for _, y in edges), default=-1) + 1
            for x in range(k + 1):
                for y in range(x + 1, k + 1 + int(x == k)):
                    if (x, y) not in edges:
                        following.add(tuple(sorted((*edges, (x, y)))))
        level = following
    return level


def check_table(v, missing, n, sharp=False):
    m = len(missing)
    b = [1] * v
    for i, j in missing:
        b[i] += 1
        b[j] += 1
    d = max(b)
    paired = d <= 2
    gap = 2**(n - 1)
    u = background(v, m, n)
    f = u[2, 2] - gap
    worst = v**n
    scale = v**(n - 3)
    for i, row in enumerate(powers(v, missing, n)):
        for j, count in enumerate(row):
            first = v**(n - 1) - ((b[i] + b[j])*v + (n - 2)*sum_b(v, m))*scale
            assert first <= count <= first + n*d*(d + n - 3)*scale
            if i != j:
                worst = min(worst, count)
            if paired:
                same = i == j or (min(i, j), max(i, j)) in missing
                assert count == u[b[i], b[j]] - (b[i]**(n - 1) if same else 0)
                if i != j:
                    if b[i] + b[j] == 4:
                        assert count == f + (0 if same else gap)
                    else:
                        assert count > f + gap
    if paired:
        assert worst == f
    else:
        assert worst < f - gap
        if n == 3:
            assert worst <= f - (v - 5)
            if sharp:
                assert worst == f - (v - 5)


def sum_b(v, m):
    return v + 2*m


def capacities():
    for v in range(1, 9):
        for n in range(10):
            for i, row in enumerate(powers(v, (), n)):
                for j, count in enumerate(row):
                    assert v*count == (v - 1)**n + (v*int(i == j) - 1)*(-1)**n
    for v in range(1, 6):
        edges = list(combinations(range(v), 2))
        for bits in product((0, 1), repeat=len(edges)):
            missing = [e for e, absent in zip(edges, bits) if absent]
            matrix = [[int(i != j and (min(i, j), max(i, j)) not in missing)
                       for j in range(v)] for i in range(v)]
            power = [[int(i == j) for j in range(v)] for i in range(v)]
            for n in range(6):
                assert power == list(powers(v, missing, n))
                for a, c in zip(power, powers(v, (), n)):
                    assert all(x <= y for x, y in zip(a, c))
                power = [[sum(a*b for a, b in zip(row, col)) for col in zip(*matrix)]
                         for row in power]


def extremes(rng):
    for m in range(1, 6):
        for missing in all_shapes(m):
            check_table(10, missing, 3)
    for v in (10, 11, 24):
        for m in range(2, v//2 + 1):
            check_table(v, [(0, 1), (0, 2)] + [(2*i-1, 2*i) for i in range(2, m)],
                        3, sharp=True)
    for n in (3, 5, 7, 9):
        v = 3*n*n + 5
        for m in (1, 2, 2*n-1, 2*n, v//2):
            for edges in ([(2*i, 2*i+1) for i in range(m)],
                          [(0, i+1) for i in range(m)],
                          rng.sample(list(combinations(range(v), 2)), m)):
                check_table(v, edges, n)


def candidates(v, m, n):
    """Enumerate all labeled deletions with their endpoint sets and walk counts."""
    pairs = list(combinations(range(v), 2))
    for deleted in combinations(pairs, m):
        a = list(powers(v, deleted, n))
        yield deleted, {x for e in deleted for x in e}, [a[i][j] for i, j in pairs]


def cube_boundary():
    """Force incident deletions by allowing only the wedge below the floor."""
    wedge = ((0, 1), (0, 2))
    for v in (8, 9):
        f = benchmark(v, 2, 3)
        low = f - (v - 5)
        assert (f, low) == {8: (28, 25), 9: (40, 36)}[v]
        pairs = list(combinations(range(v), 2))
        cases = list(candidates(v, 2, 3))
        assert max(min(c) for _, s, c in cases if len(s) < 4) == low
        for high in (f, f + 1):
            h = [low if e in wedge else high for e in pairs]
            actual = {d for d, _, c in cases if all(x >= y for x, y in zip(c, h))}
            if high == f:
                assert wedge in actual
                assert all(d in actual for d, s, _ in cases if len(s) == 4)
            else:
                assert high - low == v - 4
                assert actual == {wedge}


def criteria(rng):
    v, m, n = 10, 2, 3
    f = benchmark(v, m, n)
    pairs = list(combinations(range(v), 2))
    solutions = list(candidates(v, m, n))
    for w in range(6):
        for lo in range(f - 6, f + 2):
            demand = {e: rng.randint(lo, lo+w) for e in permutations(range(v), 2)}
            h = {(i, j): max(demand[i, j], demand[j, i]) for i, j in pairs}
            actual, predicted, allowed = set(), set(), set()
            for edges, ends, counts in solutions:
                if all(demand[i, j] <= x and demand[j, i] <= x
                       for (i, j), x in zip(pairs, counts)):
                    actual.add(edges)
                if len(ends) == 2*m and all(h[e] <= f for e in edges):
                    allowed.add(edges)
                    if all(h[i, j] <= f + 4 for i, j in combinations(sorted(ends), 2)):
                        predicted.add(edges)
            assert bool(actual) == bool(predicted)
            if w <= 4:
                assert bool(actual) == bool(allowed)
            if min(h.values()) >= f - 4 and max(h.values()) <= f + 4:
                assert actual == allowed
    for step in range(11):
        conflict = {e for e in pairs if rng.randrange(10) < step}
        h = [f + 5*int(e in conflict) for e in pairs]
        count = 0
        for edges, ends, counts in solutions:
            ok = all(x >= y for x, y in zip(counts, h))
            assert ok == (len(ends) == 2*m and all(not ends.issuperset(e) for e in conflict))
            count += ok
        free = sum(all(not set(s).issuperset(e) for e in conflict)
                   for s in combinations(range(v), 2*m))
        assert count == free * prod(range(1, 2*m, 2))

    # Odd targets gain an isolated vertex. Universal padding cannot join a free pair.
    original = list(combinations(range(5), 2))
    for size in (3, 4):
        for step in range(6):
            conflicts = {e for e in original if rng.randrange(5) < step}
            possible = any(conflicts.isdisjoint(combinations(s, 2))
                           for s in combinations(range(5), size))
            padded = conflicts | {e for e in pairs if e[1] >= 5 + size % 2}
            h = [f + 5*int(e in padded) for e in pairs]
            assert possible == any(all(x >= y for x, y in zip(c, h))
                                   for _, _, c in solutions)


def permanent():
    v, m = 10, 5
    f = benchmark(v, m, 3)
    for bits in product((0, 1), repeat=9):
        edges = {(i, j+m) for i, j in product(range(3), repeat=2) if bits[3*i+j]}
        edges.update({(3, 8), (4, 9)})
        perm = sum(all(bits[3*i+j] for i, j in enumerate(pi)) for pi in permutations(range(3)))
        count = 0
        for deleted in combinations(edges, m):
            if len(set(sum(deleted, ()))) < v:
                continue
            a = list(powers(v, deleted, 3))
            count += all(a[i][j] >= f + int((i, j) not in edges)
                         for i, j in combinations(range(v), 2))
        assert count == perm


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without optimization for the assertions.")
    seed = Random(1949)
    capacities()
    extremes(seed)
    cube_boundary()
    criteria(seed)
    permanent()
    print("Capacity, separation, demand tests and permanent checks passed.")
