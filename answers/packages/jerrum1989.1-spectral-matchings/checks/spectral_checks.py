"""Exact finite tests of simple alternating walks, tree parameters and the periodic correction."""

from collections import defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations
from math import comb, factorial, gcd, prod


def matchings(matrix, holes=()):
    n = len(matrix)
    pairs = list(range(n))

    def walk(free, weight):
        if not free:
            yield tuple(pairs), weight
            return
        i = min(free)
        for j in free - {i}:
            if matrix[i][j]:
                pairs[i] = j
                pairs[j] = i
                yield from walk(free - {i, j}, weight * matrix[i][j])
                pairs[i], pairs[j] = i, j

    yield from walk(set(range(n)) - set(holes), 1)


def simple(matrix, involution, start, end, length, return_ok=False):
    def walk(path, seen, weight):
        v = path[-1]
        if len(path) == length + 1:
            if v == end:
                yield path, weight
            return
        for w, partner in enumerate(involution):
            if w in seen and not (return_ok and len(path) == length and w == end):
                continue
            if len(path) == length and w != end:
                continue
            if matrix[v][partner]:
                yield from walk(path + (w,), seen | {w, partner}, weight * matrix[v][partner])

    yield from walk((start,), {start, involution[start]}, 1)


def switches(matrix, x, z, n, bipartite):
    forward = defaultdict(int)
    backward = defaultdict(int)
    for near, value in matchings(matrix, (x, z)):
        pi = list(near)
        if bipartite:
            pi[x] = z
            pi[z] = x
        for path, weight in simple(matrix, pi, x, pi[z], n, bipartite):
            sigma = list(near)
            for i, j in zip(path, path[1:]):
                sigma[i] = pi[j]
                sigma[pi[j]] = i
            assert all(i != j and sigma[j] == i for i, j in enumerate(sigma))
            forward[near, tuple(sigma)] += value * weight

    for sigma, value in matchings(matrix):
        if sigma[x] == z:
            continue
        for path, weight in simple(matrix, sigma, sigma[x], z, n - 1):
            pi = list(sigma)
            for i, j in zip(path, path[1:]):
                pi[i] = sigma[j]
                pi[sigma[j]] = i
            pi[x], pi[z] = x, z
            assert all(pi[j] == i for i, j in enumerate(pi))
            backward[tuple(pi), sigma] += value * weight
    assert forward and forward == backward


def collisions(matrix, tau, u, v, length, allow_return=False):
    # The initial and terminal times are identified only for the bipartite forward walk.
    n = len(matrix)
    q = [[matrix[i][tau[j]] for j in range(n)] for i in range(n)]
    powers = [[[int(i == j) for j in range(n)] for i in range(n)]]
    for _ in range(length):
        powers.append([[sum(a * b for a, b in zip(row, col)) for col in zip(*q)]
                       for row in powers[-1]])
    tests = [(i, j) for i, j in combinations(range(length + 1 - int(allow_return)), 2)
             if (i, j) != (0, length)]
    first = 0
    for i, j in tests:
        for a in range(n):
            for b in {a, tau[a]}:
                first += powers[i][u][a] * powers[j - i][a][b] * powers[length - j][b][v]

    def enumerate_walks(path, weight):
        if len(path) == length + 1:
            if path[-1] == v:
                hits = sum(path[i] in {path[j], tau[path[j]]} for i, j in tests)
                yield hits, weight
            return
        for w, step in enumerate(q[path[-1]]):
            if step:
                yield from enumerate_walks(path + [w], weight * step)

    walks = list(enumerate_walks([u], 1))
    good = sum(w for h, w in walks if not h)
    assert good == sum(w for _, w in simple(matrix, tau, u, v, length, allow_return))
    assert first == sum(h * w for h, w in walks)
    twice = sum(comb(h, 2) * w for h, w in walks)
    assert 0 <= good - powers[length][u][v] + first <= twice


def test_switches():
    for side in (3, 4, 5):
        n = 2 * side
        for bipartite in (False, True):
            if bipartite:
                matrix = [[(1 + (i + j) % side) if (i < side) != (j < side) else 0
                           for j in range(n)] for i in range(n)]
            else:
                matrix = [[min((i - j) % n, (j - i) % n) for j in range(n)] for i in range(n)]
            assert len(set(map(sum, matrix))) == 1
            sigma = next(matchings(matrix))[0]
            for z in [side + 1, side + 2]:
                if sigma[0] == z:
                    continue
                for length in [3, side]:
                    switches(matrix, 0, z, length, bipartite)
                if side == 5:
                    pi = list(next(matchings(matrix, (0, z)))[0])
                    if bipartite:
                        pi[0], pi[z] = z, 0
                    collisions(matrix, pi, 0, pi[z], 5, bipartite)
                    collisions(matrix, sigma, sigma[0], z, 4)


def periodic(offset, base):
    acc = Fraction(0)
    scale = Fraction(1)
    for x, y in zip(offset, base):
        acc += x * scale
        scale *= y
    first = acc / (1 - scale)
    solution = [first]
    for x, y in zip(offset, base):
        solution.append((solution[-1] - x) / y)
    assert first == solution[-1]
    return solution[:-1]


def trees(shift):
    return ([1, 1, 2, 1][shift:] + [1, 1, 2, 1][:shift],
            [4, 2, 4, 3][shift:] + [4, 2, 4, 3][:shift])


def correction(shift):
    z, r = trees(shift)
    assert prod(r) == 96
    assert all(z[i - 1] + r[i] * z[(i + 1) % 4] == 5 for i in range(4))
    assert z[0] == z[1] == 1
    a = [Fraction(z[i - 1] * z[i], 5) for i in range(4)]
    variance = [1 / v for v in periodic([1 / x for x in a], [Fraction(1, y) for y in r])]
    b = [r[i] * variance[(i + 1) % 4] for i in range(4)]
    s = [y / (x + y) for x, y in zip(a, b)]
    xi = periodic([v * v for v in s], [-(1 - v) ** 2 for v in s])
    g = [(1 - xi[(i + 1) % 4]) / (2 * (a[i] + b[i])) for i in range(4)]
    slope = g[1] + g[3] - g[0] - g[2]
    assert slope == (-1) ** shift * Fraction(950, 450177)
    if not shift:
        assert variance == [Fraction(38, 255), Fraction(19, 130),
                            Fraction(19, 70), Fraction(19, 90)]
        assert s == [Fraction(38, 51), Fraction(19, 26),
                     Fraction(19, 28), Fraction(19, 36)]
        assert g == [Fraction(6805, 21437), Fraction(3305, 8827),
                     Fraction(4115, 12222), Fraction(8365, 29682)]
    return slope


def power(polynomial, exponent, top):
    result = [1]
    for _ in range(exponent):
        new = [0] * min(top + 1, len(polynomial) + len(result) - 1)
        for i, x in enumerate(result):
            for j, y in enumerate(polynomial[:len(new) - i]):
                new[i + j] += x * y
        result = new
    return result


def tree_ratio(k, m, shift, exact):
    z, r = trees(shift)
    f = [comb(k, i) for i in range(k + 1)]
    if not exact:
        f = list(map(Decimal, f))
    leaf_groups = 5
    signed = k
    for i in range(1, 4 * m + 1):
        signed += (-1) ** i * leaf_groups * k * z[i % 4]
        if i < 4 * m:
            leaf_groups *= r[i % 4]
    assert 5 * signed == (5 - z[-1]) * leaf_groups * k
    for i in reversed(range(1, 4 * m)):
        size = k * z[i % 4]
        g = power(f, r[i % 4], size)
        f = [x * (factorial(size) // factorial(j)) for j, x in enumerate(g[::-1])]
        if exact:
            scale = gcd(*f)
            f = [x // scale for x in f]
        else:
            scale = f[0]
            f = [x / scale for x in f]
    g = power(f, 5, k)
    if exact:
        return Fraction(g[k - 1], g[k] * k)
    return g[k - 1] / (g[k] * k)


def test_trees():
    with localcontext() as context:
        context.prec = 42
        for shift in (0, 3):
            slope = correction(shift)
            for k in [5, 10, 15]:
                q = tree_ratio(k, 1, shift, True)
                y = tree_ratio(k, 1, shift, False)
                assert abs(y - Decimal(q.numerator) / q.denominator) < Decimal("1e-36")
            # Numerical check of the asymptotic calculation, separate from the rational identities.
            for k in [5, 10, 30, 60]:
                x = tree_ratio(k, 7, shift, False)
                y = tree_ratio(k, 8, shift, False)
                drift = (y / x).ln() * k
                theory = Decimal(slope.numerator) / slope.denominator
                assert abs(drift - theory) * k < Decimal("0.002")


if __name__ == "__main__":
    test_switches()
    test_trees()
    print("Alternating walk and tree checks passed.")
