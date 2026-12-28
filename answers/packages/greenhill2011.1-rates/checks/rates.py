"""Exact small-state and projection checks for the two-arc switch chain."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb

def regular(n, d):
    """Generate labelled loopless rows, capping column sums at d."""
    left = [d] * n

    def fill(i):
        if i == n:
            yield frozenset()
            return
        available = [x for x in range(n) if x != i and left[x]]
        for row in combinations(available, d):
            for x in row:
                left[x] -= 1
            if max(left) <= n - i - 1:
                for rest in fill(i + 1):
                    yield rest.union((i, x) for x in row)
            for x in row:
                left[x] += 1

    yield from fill(0)


def switched(g, loops):
    for (i, j), (k, l) in combinations(g, 2):
        if (i, l) in g or (k, j) in g:
            continue
        if loops or (i != l and j != k):
            yield g - {(i, j), (k, l)} | {(i, l), (k, j)}


def mat(g, n, s):
    return [[n * ((i, j) in g) - s for j in range(n)] for i in range(n)]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def gram(rows):
    return [[dot(x, y) for y in rows] for x in rows]


def fourth(rows):
    return sum(dot(x, x) for x in gram(rows))


def test_graphs():
    for n in range(4, 6):
        full = frozenset((i, j) for i in range(n) for j in range(n) if i != j)
        for s in range(1, (n - 1) // 2 + 1):
            m = n * s
            family = set(regular(n, s))
            seen = set()
            queue = [min(family, key=sorted)]
            for g in queue:
                if g in seen:
                    continue
                seen.add(g)
                b = mat(g, n, s)
                bb = gram(b)
                cube = [[dot(row, col) for col in zip(*b)] for row in bb]
                allowed = set(switched(g, False))
                assert allowed <= family
                queue.extend(allowed - seen)
                assert {full - h for h in allowed} == set(switched(full - g, False))
                # Same-tail or same-head swaps exchange stub labels harmlessly.
                den = comb(m, 2)
                alpha = 1 - F(len(allowed) + 2 * n * comb(s, 2), den)
                rho = F(s, n)
                assert 0 <= alpha <= 6 * rho
                assert (1 - alpha) / (1 - rho) + alpha**2 / rho <= 1 + 38 * rho

                loss = [[0] * n for _ in range(n)]
                error = [[0] * n for _ in range(n)]
                for h in switched(g, True):
                    for (i, j) in g ^ h:
                        delta = 1 if (i, j) in g else -1
                        loss[i][j] += delta
                        if h not in allowed:
                            error[i][j] += delta
                    if h in allowed:
                        c = mat(h, n, s)
                        linear = 4 * sum(cube[i][j] * (c[i][j] - b[i][j])
                                         for i, j in g ^ h)
                        assert abs(fourth(c) - fourth(b) - linear) <= 100 * s * n**4
                for i, j in product(range(n), repeat=2):
                    assert n**3 * loss[i][j] == n**2 * (m - s*s) * b[i][j] + cube[i][j]
                assert all(sum(map(abs, row)) <= 4*s*s for row in [*error, *zip(*error)])
            assert seen == family


def psd(a):
    """Schur complements of a symmetric rational matrix."""
    n = len(a)
    assert a == [list(col) for col in zip(*a)]
    for k in range(n):
        assert a[k][k] >= 0
        if a[k][k] == 0:
            assert not any(a[k][k:])
            continue
        for j in range(k + 1, n):
            ratio = F(a[j][k], a[k][k])
            for l in range(k + 1, n):
                a[j][l] -= ratio * a[k][l]


def test_freezing():
    for m in range(2, 8):
        k = m // 2
        states = list(map(set, combinations(range(m), k)))
        # Gram of all unit centered occupancy vectors, subtracted from 2I.
        p = F(k, m)
        gram_cost = []
        for x in states:
            row = []
            for y in states:
                z = sum(((i in x) - p) * ((i in y) - p) for i in range(m))
                row.append(2 * (x == y) - z / (len(states) * p * (1 - p)))
            gram_cost.append(row)
        psd(gram_cost)


def test_triples():
    # Nonconstant columns are singletons or doubletons. Group assignments by
    # the resulting row sums, including unequal residual margins.
    for size in range(1, 6):
        for m in range(size + 1):
            groups = defaultdict(list)
            for word in product(range(3), repeat=size):
                signs = tuple(word[m:].count(i) - word[:m].count(i) for i in range(3))
                rows = tuple(tuple(x == i for x in word) for i in range(3))
                groups[signs].append(rows)
            for counts, group in groups.items():
                n = len(group)
                # K = 3I minus the three conditional expectations.
                gap = F(11, 10) if m == 0 and len(set(counts)) == 1 else F(1)
                test = []
                for x in group:
                    p = [F(1, sum(u[i] == x[i] for u in group)) for i in range(3)]
                    row = []
                    for y in group:
                        e = sum(p[i] for i in range(3) if x[i] == y[i])
                        row.append((3 - gap) * (x == y) - e + gap / n)
                    test.append(row)
                psd(test)


if __name__ == "__main__":
    test_graphs()
    test_freezing()
    test_triples()
    print("Switch, likelihood, matrix and projection checks passed.")
