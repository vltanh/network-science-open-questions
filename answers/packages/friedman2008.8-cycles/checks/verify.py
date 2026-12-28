"""Exact tests for occurrence weights, detached cycles and selective traces."""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations, product
from math import comb, factorial, prod

Q0 = 3


def mul(a, b):
    return tuple(tuple(sum(x * y for x, y in zip(row, col)) for col in zip(*b))
                 for row in a)


@cache
def subcritical(edges, q=Q0):
    """Solve (q I - H²) x = 1. Positivity is equivalent to rho(H) < sqrt(q)."""
    darts = tuple(d for x, y in edges for d in ((x, y), (y, x)))
    h = tuple(tuple(int(y == z and j != (i ^ 1)) for j, (z, _) in enumerate(darts))
              for i, (_, y) in enumerate(darts))
    a = [[Q(q * (i == j) - v) for j, v in enumerate(row)] + [Q(1)]
         for i, row in enumerate(mul(h, h))]
    for i in range(len(a)):
        pivot = next((j for j in range(i, len(a)) if a[j][i]), None)
        if pivot is None:
            return False
        a[i], a[pivot] = a[pivot], a[i]
        a[i] = [v / a[i][i] for v in a[i]]
        for j in range(len(a)):
            if j != i and a[j][i]:
                a[j] = [v - a[j][i] * w for v, w in zip(a[j], a[i])]
    return all(row[-1] > 0 for row in a)


def subsets(items):
    for k in range(len(items) + 1):
        yield from combinations(items, k)


def permutations_graph(ps):
    moves = {}
    for i, perm in enumerate(ps):
        for a, b in enumerate(perm):
            moves[a, 2*i] = b, (i, a, b)
            moves[b, 2*i+1] = a, (i, a, b)
    return moves


def occurrences(p, q):
    for a in range(len(p)):
        e, f = (0, a, p[a]), (1, a, q[a])
        if p[a] == a:
            yield 0, (e,)
        if q[a] == a:
            yield 1, (f,)
        if p[a] == q[a] == a:
            yield 2, (e, f)
        if p[a] == q[a] != a:
            yield 3, (e, f)
        if a < p[a] and p[p[a]] == a:
            yield 4, (e, (0, p[a], a))


def selective(moves, start, k, width):
    for letters in product(range(4), repeat=k):
        if any((i ^ 1) == j for i, j in zip(letters, letters[1:])):
            continue
        x = start
        path = []
        for c in letters:
            x, e = moves[x, c]
            path.append((c, e))
        if x != start:
            continue
        for i in range(k):
            edges = {e for _, e in path[i:i+width]}
            if not subcritical(tuple(sorted((u, v) for _, u, v in edges))):
                break
        else:
            yield tuple(path)


def vertices(edges):
    return {x for _, u, v in edges for x in (u, v)}


def relabel(path, marked, names):
    def edge(e):
        i, a, b = e
        return i, names[a], names[b]
    walk = tuple((c, edge(e)) for c, e in path)
    copies = tuple(sorted((i, tuple(sorted(map(edge, es)))) for i, es in marked))
    return walk, copies


def union(path, marked):
    return {e for _, e in path} | {e for _, es in marked for e in es}


def forms(path, marked):
    v = sorted(vertices(union(path, marked)))
    for order in permutations(range(len(v))):
        yield relabel(path, marked, dict(zip(v, order)))


def detached(path, marked):
    touching = [vertices(es) for _, es in marked]
    used = vertices(e for _, e in path)
    free = []
    core = []
    for j, (i, es) in enumerate(marked):
        if (i != 2 and not touching[j] & used and
                all(j == h or not touching[j] & s for h, s in enumerate(touching))):
            free.append(i)
        else:
            core.append((i, es))
    return tuple(core), Counter(free)


def falling(n, k):
    return factorial(n) // factorial(n-k)


def weight(n, path, marked):
    core, free = detached(path, marked)
    edges = union(path, marked)
    v = len(vertices(edges))
    a = len(edges) - v
    rest = union(path, core)
    assert a == len(rest) - len(vertices(rest)) >= 0
    # A connected marked double loop has order one. The only nontrivial
    # cycle symmetry among the types in this test is the transposition.
    fix = Counter(forms(path, core))
    aut = fix[min(fix)] * prod(factorial(k) * (2 if i == 4 else 1)**k
                               for i, k in free.items())
    assert aut == sum(y == (path, marked) for y in forms(path, marked))
    den = prod(falling(n, sum(g == i for g, _, _ in edges)) for i in range(2))
    return Q(falling(n, v), aut * den)


def test_patterns(n):
    states = factorial(n)**2
    counts = Counter()
    direct = Counter()
    expanded = Counter()
    modes = set()
    z = (2, -1, 3, -2, 0)
    for ps in product(permutations(range(n)), repeat=2):
        marks = tuple(occurrences(*ps))
        moves = permutations_graph(ps)
        degree = [sum(i == t for i, _ in marks) for t in range(len(z))]
        dense = prod(y**e for y, e in zip(z, degree))
        for k in range(4):
            paths = [()] if k == 0 else [
                p for x in range(n) for p in selective(moves, x, k, 2)]
            direct[k] += dense * len(paths)
            for subset in subsets(marks):
                factor = prod(z[i] - 1 for i, _ in subset)
                expanded[k] += len(paths) * factor
                for path in paths:
                    pair = min(forms(path, subset))
                    counts[pair] += 1
                    if path and subset:
                        part, free = detached(*pair)
                        modes.add((bool(part), bool(free)))
    assert expanded == direct
    if n >= 3:
        assert {(False, True), (True, False), (True, True)} <= modes
    for (path, marked), actual in counts.items():
        assert weight(n, path, marked) == Q(actual, states)


def exp_trunc(t, k):
    return sum(Q(t**j, factorial(j)) for j in range(k+1))


def loops(n, u, v, w):
    """PGF with common fixed points for two independent permutations."""
    return sum(Q((u*v*(w-1))**j, factorial(j) * falling(n, j)) *
               exp_trunc(u-1, n-j) * exp_trunc(v-1, n-j) for j in range(n+1))


def test_loops():
    for n in range(1, 6):
        mass = Counter()
        for p, q in product(permutations(range(n)), repeat=2):
            i, j, k = (sum(t == a for t, _ in occurrences(p, q)) for a in range(3))
            mass[i, j, k] += 1
        for u, v, w in product((-1, 0, 1, 2), repeat=3):
            actual = sum(c*u**i*v**j*w**k for (i, j, k), c in mass.items())
            assert Q(actual, factorial(n)**2) == loops(n, u, v, w)
        # On a single step all loops are selective for q=3.
        hit = sum(c*2*(i+j) for (i, j, _), c in mass.items() if i > 0)
        assert Q(hit, factorial(n)**2) == 4 - 2 * exp_trunc(-1, n)


def test_single_permutation():
    """Mark fixed points and transpositions, and count walks with window two."""
    def series(m, z, w):
        return sum(Q((w-1)**j, 2**j * factorial(j)) * exp_trunc(z-1, m-2*j)
                   for j in range(m//2+1))

    for n in range(1, 8):
        records = Counter()
        for perm in permutations(range(n)):
            period = []
            for x in range(n):
                r = 1
                y = perm[x]
                while y != x:
                    y = perm[y]
                    r += 1
                period.append(r)
            records[tuple(sorted(period))] += 1
        for z, w in ((0, 0), (-1, 3), (2, 1)):
            for k in (1, 3, 4, 6, 12):
                obs = sum(c*z**p.count(1)*w**(p.count(2)//2) *
                          2*sum(r > 2 and k % r == 0 for r in p)
                          for p, c in records.items())
                target = 2*sum(series(n-r, z, w) for r in range(3, n+1) if k % r == 0)
                assert Q(obs, factorial(n)) == target


def test_difference():
    q = 9
    a = [q**k * (comb(k, 3) - 2*k + 5) + (-3)**k * (k+1)**2 for k in range(45)]
    b = [(-3)**k * (k+1)**2 for k in range(45)]
    for _ in range(4):
        a = [y - q*x for x, y in zip(a, a[1:])]
        b = [y - q*x for x, y in zip(b, b[1:])]
    assert a == b


if __name__ == "__main__":
    for n in (1, 2, 3):
        test_patterns(n)
    test_loops()
    test_single_permutation()
    test_difference()
    print("Occurrence weights, overlaps, marked traces and differences passed.")
