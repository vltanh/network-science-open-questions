"""Exact finite checks for spanning-tree counts with prescribed multidegrees."""

from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, inf, prod


def subsets(a, start=0, stop=None):
    a = tuple(a)
    for k in range(start, 1 + (len(a) if stop is None else min(stop, len(a)))):
        yield from combinations(a, k)


def realizations(d):
    """Complete a row at a time, keeping the residual list realizable."""
    n = len(d)
    a = [[0] * n for _ in d]
    rem = list(d)

    def rows(i):
        if i == n - 1:
            assert rem[i] == 0
            yield tuple(map(tuple, a))
            return
        half = sum(rem[i:]) // 2 - rem[i]

        def fill(j, left):
            if j == n:
                if left == 0:
                    yield from rows(i + 1)
                return
            lo = max(0, rem[j] - half, left - sum(rem[j + 1:]))
            for x in range(lo, min(left, rem[j]) + 1):
                a[i][j] = a[j][i] = x
                rem[j] -= x
                yield from fill(j + 1, left - x)
                rem[j] += x

        yield from fill(i + 1, rem[i])

    yield from rows(0)


def count(a):
    """Bareiss elimination on a principal Laplacian submatrix."""
    b = [[sum(row) if j == i else -x for j, x in enumerate(row[:-1])]
         for i, row in enumerate(a[:-1])]
    prev = 1
    for k in range(len(b) - 1):
        pivot = b[k][k]
        if not pivot:  # The principal matrix is positive semidefinite.
            return 0
        for i in range(k + 1, len(b)):
            for j in range(k + 1, len(b)):
                b[i][j], r = divmod(b[i][j] * pivot - b[i][k] * b[k][j], prev)
                assert not r
        prev = pivot
    return b[-1][-1]


@cache
def prufer(n):
    trees = []
    for word in product(range(n), repeat=n - 2):
        d = [1 + word.count(i) for i in range(n)]
        tree = []
        for j in word:
            i = d.index(1)
            tree.append(tuple(sorted((i, j))))
            d[i] -= 1
            d[j] -= 1
        tree.append(tuple(i for i in range(n) if d[i]))
        trees.append(frozenset(tree))
    return trees


def mask_sum(a, mask):
    return sum(x for i, x in enumerate(a) if mask >> i & 1)


def parity_interval(a, lo, hi, parity):
    """Binary searches and a digit recurrence on a superincreasing list."""
    def lower(bound):
        u, v = 0, 1 << len(a)
        while u < v:
            k = (u + v) // 2
            if mask_sum(a, k) < bound:
                u = k + 1
            else:
                v = k
        return u

    l, r = lower(lo), lower(hi + 1) - 1
    if l > r:
        return False
    states = {(True, True, 0)}
    for i in reversed(range(len(a))):
        x, y = l >> i & 1, r >> i & 1
        states = {(lb and b == x, ub and b == y, (t + b * a[i]) % 2)
                  for lb, ub, t in states for b in (0, 1)
                  if (not lb or b >= x) and (not ub or b <= y)}
    return any(t == parity for _, _, t in states)


def split(d):
    """Test for a disconnected realization. The last vertex is a hub."""
    r = sum(d) // 2 - d[-1]
    small = sorted(x for x in d[:-1] if 2 * x <= r)
    big = [x for x in d[:-1] if 2 * x > r]
    first = None
    total = 0
    rest = []
    for x in small:
        if (x + total) % 2 == 0:
            if x <= total:
                return True
        elif first is not None and x <= total - first:
            return True
        if first is None and x % 2:
            first = x
        else:
            assert sum(rest) < x
            rest.append(x)
        total += x
    for b in subsets(big, 1, 3):
        for f in ([0] if first is None else [0, first]):
            s = sum(b) + f
            if parity_interval(rest, 2 * max(b) - s, 2 * r - s, s % 2):
                return True
    return False


def signed_states(d):
    sums = {0}
    for x in d:
        sums = {s + y for s in sums for y in (-x, 0, x)}
    n = len(d)
    return {s + q for s in sums for q in range(-n, n + 1) if 0 <= s + q <= max(d)}


def positive_minimum(d):
    """Tabulate feasible internal degrees and best counts by branch and triangle splits."""
    states = signed_states(d)

    @cache
    def table(A, v, free):
        if len(A) == 1:
            return {0: 1}
        others = A - {v}
        out = defaultdict(lambda: inf)

        def keep(s, val):
            if s <= d[v] and s in states:
                out[s] = min(out[s], val)

        if free:
            first = min(others)
            for extra in subsets(others - {first}):
                B = frozenset(extra) | {first}
                for u in B:
                    for t, val in table(B, u, False).items():
                        a = d[u] - t
                        if a > 0:
                            for z, tail in table(A - B, v, True).items():
                                keep(z + a, a * val * tail)
        else:
            out.update(table(A, v, True))
            for u, w in combinations(others, 2):
                labels = tuple(others - {u, w})
                for part in product(range(3), repeat=len(labels)):
                    children = []
                    for i, root in enumerate((v, u, w)):
                        block = frozenset(j for j, k in zip(labels, part) if k == i) | {root}
                        children.append(table(block, root, True).items())
                    for (s, p), (t, q), (z, e) in product(*children):
                        for root_s in states:
                            c, rem = divmod(d[u] - t + d[w] - z + s - root_s, 2)
                            a, b = d[u] - t - c, d[w] - z - c
                            if rem == 0 and min(a, b, c) > 0:
                                keep(root_s, (a * b + b * c + c * a) * p * q * e)
        return dict(out)

    result = table(frozenset(range(len(d))), len(d) - 1, False)[d[-1]]
    table.cache_clear()
    return result


@cache
def cycles(n, edges):
    answer = []
    for block in subsets(range(n), 3):
        for perm in permutations(block[1:]):
            if perm[0] > perm[-1]:
                continue
            p = block[:1] + perm
            cycle = frozenset(tuple(sorted((i, j))) for i, j in zip(p, p[1:] + p[:1]))
            if cycle <= edges:
                answer.append((frozenset(p), cycle))
    return answer


def support_test(a, reserve=None):
    """Check disjointness and separation, including after tree reservation."""
    n = len(a)
    edges = {(i, j): a[i][j] - int(reserve is not None and (i, j) in reserve)
             for i, j in combinations(range(n), 2)}
    support = frozenset(e for e in edges if edges[e])
    rings = cycles(n, support)
    for _, cycle in rings:
        assert len(cycle) % 2
        if reserve is None:
            assert len(cycle) == 3
    cut = {e for e in support if edges[e] == 1 and all(e not in ring for _, ring in rings)}
    if reserve is None:
        assert len(rings) <= 2
        if 2 * max(map(sum, a)) < sum(map(sum, a)):
            assert len(cut) <= 2
    for (x, _), (y, _) in combinations(rings, 2):
        reach = set(x)
        for _ in range(n):
            for i, j in support - cut:
                if i in reach or j in reach:
                    reach.update((i, j))
        assert reach.isdisjoint(y)


def check_degrees(d):
    n, m = len(d), sum(d) // 2
    D = d[-1]
    r = m - D
    scores = {}
    for a in realizations(d):
        assert tuple(map(sum, a)) == d
        value = count(a)
        if n <= 5:
            assert value == sum(prod(a[i][j] for i, j in t) for t in prufer(n))
        scores[a] = value
    assert scores
    lo, hi = min(scores.values()), max(scores.values())
    assert (lo == 0) == split(d)
    assert (hi > 0) == (m >= n - 1)
    if D == m:
        assert len(scores) == 1 and hi == prod(d[:-1])
    if lo > 0:
        assert positive_minimum(d) == lo
        if 0 < r <= d[0]:
            assert lo == prod(d[2:-1]) * (d[0] * d[1] - r * r)
        for a in scores:
            if scores[a] == lo:
                support_test(a)
                assert sum(a[i][-1] < d[i] and 2 * d[i] > r for i in range(n - 1)) <= 10
    if m == n:
        pos = {x for x in scores.values() if x}
        H = sum(x >= 2 for x in d)
        assert pos == ({n} if d[0] == 2 else set(range(2, H + 1)))
    if n <= 5 and hi:
        conn = min(x for x in scores.values() if x)
        for a in scores:
            if scores[a] == conn:
                for tree in prufer(n):
                    if all(a[i][j] for i, j in tree):
                        support_test(a, tree)


def small_lists():
    for n, limit in ((2, 9), (3, 8), (4, 7), (5, 5), (6, 5), (7, 3), (8, 2)):
        for d in combinations_with_replacement(range(1, limit + 1), n):
            if sum(d) % 2 == 0 and 2 * d[-1] <= sum(d):
                check_degrees(d)
    for a in ((1, 2, 4, 9), (2, 3, 17, 40, 200), (4, 15, 37, 98)):
        for lo in range(0, sum(a) + 3, 3):
            for width in (-1, 0, 1, 8, 35):
                for parity in (0, 1):
                    assert parity_interval(a, lo, lo + width, parity) == any(
                        lo <= sum(s) <= lo + width and sum(s) % 2 == parity for s in subsets(a))
    for d in ((7, 19, 100, 400, 500, 1000), (4, 7, 15, 34, 67, 685, 702),
              (11, 17, 48, 94, 100, 222), (21, 26, 55, 76, 303, 415)):
        assert sum(d) % 2 == 0
        assert split(d) == any(2 * max(s) <= sum(s) <= sum(d) - 2 * d[-1] and sum(s) % 2 == 0
                               for s in subsets(d[:-1], 1))
    # The simplex formula gives an independent test with widely spaced binary states.
    d = (10**21 + 5, 10**22 + 20, 10**23, 10**24, 10**25)
    r = d[0] - 3
    d += (sum(d) - 2 * r,)
    assert not split(d)
    assert positive_minimum(d) == prod(d[2:-1]) * (d[0] * d[1] - r * r)


def det(a):
    total = 0
    n = len(a)
    for p in permutations(range(n)):
        inversions = sum(p[i] > p[j] for i, j in combinations(range(n), 2))
        total += (-1)**inversions * prod(a[i][j] for i, j in enumerate(p))
    return total


def rational_centre(a, k):
    """Build the exact fractional centre x_ij=k a_i a_j without solving for its weights."""
    n = len(a)
    N = comb(n, 2)
    v = range(n)
    w = tuple(k * x * sum(a) for x in a)
    W = sum(w)
    base = prod(w) / W
    d = tuple(k * x * (sum(a) - x) for x in a)
    assert all(x.denominator == 1 for x in d) and sum(d) % 2 == 0
    d = tuple(map(int, d))
    least = inf
    best = -1
    winners = []
    for idx, m in enumerate(realizations(d)):
        value = count(m)
        error = [[m[i][j] - (w[i] * w[j] / W if i != j else 0) for j in v] for i in v]
        loss = sum(error[i][j]**2 / (w[i] * w[j]) for i in v for j in v)
        if idx < 4:
            # Conjugate the scaled deviation by a diagonal square root to keep entries rational.
            ratio = [[int(i == j) - error[i][j] / w[i] for j in v] for i in v]
            assert det(ratio) * base == value
        assert value <= base and (value == base) == (loss == 0)
        least = min(least, loss)
        if value > best:
            best = value
            winners.clear()
        if value == best:
            winners.append((loss, error))
    assert W * least <= 4 * N
    for loss, error in winners:
        assert max(abs(e) for row in error for e in row) <= 18 * N
        if W < 72 * N:
            continue
        assert W * loss <= 8 * N
        row = [sum(error[i][j]**2 / (w[i] * w[j]) for j in v) for i in v]
        arcs = []
        for i, j in combinations(v, 2):
            e = error[i][j]
            if abs(e) > 2 and (abs(e) - 2)**2 > F(9, 4) * w[i] * w[j] * row[i] * row[j]:
                arcs += [(i, j + n), (j, i + n)] if e > 0 else [(j + n, i), (i + n, j)]
        rank = {}
        for t in range(2 * n):
            ready = [i for i in range(2 * n) if i not in rank and
                     all(j in rank for j, k in arcs if k == i)]
            assert ready
            rank[ready[0]] = t
        assert sum(abs(rank[i] - rank[j + n]) * abs(error[i][j])
                   for i in v for j in v) <= 64 * n * N


def sharp_hubs(t):
    d = (2 * t,) * t + (5 * t * t,) * 2
    value = (2 * t)**t * 9 * t * t // 2
    attained = False
    for a in realizations(d):
        y = count(a)
        is_shape = a[-1][-2] == 4 * t * t and all(
            a[i][-1] == a[i][-2] == t for i in range(t))
        assert y <= value and (y == value) == is_shape
        attained |= is_shape
    assert attained


def add(a, i, j, x):
    a[i][j] += x
    a[j][i] += x


def maximum_gap(items, exists, p):
    """Test the star determinant, threshold and binary residual exchanges for two bins."""
    n = 8
    assert len(items) == 6 and sum(items) % 2 == 0
    A = 100 * n**(p + 2) * (max(items) + 1)**2
    Q = 10**6 * n**2
    a = [A + x for x in items] + [A, A]
    B = Q * A * sum(a)
    base = [[Q * x * y if i != j else 0 for j, y in enumerate(a)] for i, x in enumerate(a)]
    beta = [F(A, A + x) for x in items]
    t0 = count(base)
    common = t0 * prod(1 + b / B for b in beta)
    c = F(1, (B + 1)**2 * A)
    upper = common * (1 + sum(1 / (B + b) for b in beta) / 2)**2
    threshold = upper * (1 - c**2 / 64)
    winning = False
    for residual in realizations((1,) * 6 + (3, 3)):
        if residual[-1][-2] > 1:
            continue
        x = [[u + v for u, v in zip(row, extra)] for row, extra in zip(base, residual)]
        tau = count(x)
        d = list(map(sum, x))
        assert min(d) * (1 + F(1, n**p)) >= max(d) and all(v % 2 for v in d)
        if residual[-1][-2] == 1:
            i, j = next((i, j) for i, j in combinations(range(6), 2) if residual[i][j])
            add(x, 6, 7, -1)
            add(x, i, j, -1)
            add(x, i, 6, 1)
            add(x, j, 7, 1)
            assert count(x) > tau
            assert (1 - beta[i]) * (1 - beta[j]) >= F(1, 4 * A**2)
            continue
        groups = [[i for i in range(6) if residual[j][i]] for j in (6, 7)]
        sums = [sum(items[i] for i in g) for g in groups]
        factors = [1 + sum(1 / (B + beta[i]) for i in g) for g in groups]
        assert common * prod(factors) == tau
        assert (tau >= threshold) == (sums[0] == sums[1])
        if tau >= threshold:
            winning = True
            assert tau * (1 - c**2 / 128) > threshold
    assert winning == exists


def support_sharpness():
    def verify(d, edges, expected):
        assert not split(d)
        g = [[0] * len(d) for _ in d]
        for e in edges:
            add(g, *e)
        assert tuple(map(sum, g)) == d and count(g) == expected
        assert min(map(count, realizations(d))) == expected == positive_minimum(d)

    verify((2, 3, 4, 8, 9), [(1, 2, 3), (2, 0, 1), (0, 4, 1), (4, 3, 8)], 24)
    verify((5, 6, 8, 21, 21, 21),
           [(0, 1, 1), (1, 2, 5), (2, 0, 3), (0, 5, 1),
            (5, 3, 10), (3, 4, 11), (4, 5, 10)], 7360)


def triple_gap():
    def weight(a, b, c):
        return (2 * (a * b + a * c + b * c) - a*a - b*b - c*c) / 4

    ideal = [F(3, 4), 1, F(7, 4), 3]
    for n in (6, 15, 99):
        eps = F(1, 1000 * n**2)
        for k, value in enumerate(ideal):
            degrees = [F(2)] * k + [F(1)] * (3 - k)
            assert weight(*degrees) == value
            for signs in product((-1, 1), repeat=3):
                y = [v + s * eps for v, s in zip(degrees, signs)]
                assert weight(*y) >= (1 - 20 * eps) * value
    for length in range(2, 24):
        gap = min(prod(ideal[t] for t in types) for types in
                  combinations_with_replacement(range(4), length)
                  if sum(types) == length and 0 in types)
        assert gap == F(21, 16)


def layers(X, Y, Z, repeats, exists):
    """Verify code implications, scale inequalities and a tree of bundles when possible."""
    k = len(X)
    n = 3 * k * repeats
    assert sum(X) + sum(Y) == sum(Z)
    x = [4 * a + 1 for a in X]
    y = [4 * b + 3 for b in Y]
    z = [4 * c + 4 for c in Z]
    codes = x + y + z
    assert len(set(codes)) == 3 * k
    L = 10**4 * n**3 * (1 + max(codes))
    assignments = [p for p in permutations(y) if sorted(a + b for a, b in zip(x, p)) == sorted(z)]
    assert bool(assignments) == exists
    for u, v in combinations(x + y, 2):
        if u + v in z:
            assert (u in x) != (v in x)
    a = [[0] * n for _ in range(n)]
    d = []
    units = []
    scale = 1
    past = 0
    for t in range(repeats):
        Q = (100 * L * n)**12 * (1000 * L * n)**(t + 1 if repeats > 1 else 0)
        S = L * Q
        H = Q // (100 * n)
        assert H > past and H**9 >= 2**12 * S**8
        scale *= S**(2 * k)
        degree = [S + Q * v for v in x + y] + [2 * S + Q * w for w in z]
        first = len(d)
        d.extend(degree)
        units.extend(range(first + 2 * k, first + 3 * k))
        past = max(degree) + 2
        if exists:
            for i, (u, v) in enumerate(zip(x, assignments[0])):
                hub = first + 2 * k + z.index(u + v)
                for j in (i, k + y.index(v)):
                    add(a, first + j, hub, degree[j])
    for i, j in zip(units, units[1:]):
        add(a, i, j, 1)
        d[i] += 1
        d[j] += 1
    assert len(set(d)) == n and sum(d) % 2 == 0 and 2 * max(d) <= sum(d)
    if repeats == 1:
        assert max(d) <= (2 + F(1, n)) * min(d)
    if exists:
        assert list(map(sum, a)) == d
        assert count(a) == prod(v for i, v in enumerate(d) if i not in units)
        assert scale <= count(a) < (1 + F(1, n)) * scale


def main():
    small_lists()
    support_sharpness()
    for a, k in (((1, 1, 1, 4), F(1, 3)), ((1, 1, 1, 4), F(29, 3)),
                 ((1, 1, 1, 3, 7), F(1, 6)), ((1, 1, 1, 1, 3), F(1, 6)),
                 ((1, 1, 2, 3, 4), F(1))):
        rational_centre(a, k)
    for t in (2, 3):
        sharp_hubs(t)
    maximum_gap([1, 2, 3, 4, 5, 7], True, 1)
    maximum_gap([1, 2, 3, 4, 5, 15], False, 2)
    triple_gap()
    for layers_count in (1, 3):
        layers([1, 4, 9], [2, 3, 7], [3, 7, 16], layers_count, True)
        layers([1, 4, 9], [2, 3, 7], [4, 9, 13], layers_count, False)
    print("Exact spanning-tree checks passed.")


if __name__ == "__main__":
    main()
