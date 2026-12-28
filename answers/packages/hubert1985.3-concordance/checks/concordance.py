#!/usr/bin/env python3
"""Exact tuple counts and comparisons with lexicographic enumeration."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations, product
from math import factorial, perm
from random import Random


def divide(x, y):
    value, remainder = divmod(x, y)
    assert remainder == 0
    return value


def counts(U, V, m):
    """Return active counts A, B and tuple counts Con, Dis using occupied cells."""
    n = len(U)
    assert len(V) == n and 1 <= m <= n - 2
    M = n - 2
    table = Counter(zip(U, V))
    rows, cols = Counter(U), Counter(V)
    falling = [0] * m + [factorial(m)]
    for t in range(m + 1, M + 1):
        falling.append(divide(falling[-1] * t, t - m))
    total = falling[M]

    def marginal(sizes):
        return sum(h * k * (total - falling[n - h - k])
                   for (i, h), (j, k) in product(sizes.items(), repeat=2) if i != j)

    def later(u, b, w):
        if u == b:
            return 0
        none = divide(falling[M - b] - falling[M - u], u - b)
        return divide(w - none, b)

    raw = joint = 0
    for (i, j), (p, q) in product(table, repeat=2):
        if i == p or j == q:
            continue
        a, b = rows[i] + rows[p] - 2, cols[j] + cols[q] - 2
        if not (a and b):
            continue
        same_left, same_right = table[i, j] - 1, table[p, q] - 1
        cross_left, cross_right = table[i, q], table[p, j]
        u = a + b - same_left - same_right - cross_left - cross_right
        w = divide(total - falling[M - u], u)
        P, Q = rows[i] - rows[p], cols[j] - cols[q]
        only_P = P - (same_left + cross_left - cross_right - same_right)
        only_Q = Q - (same_left + cross_right - cross_left - same_right)
        size = table[i, j] * table[p, q]
        raw += size * (w * (same_left + same_right - cross_left - cross_right)
                       + later(u, b, w) * only_P * Q
                       + later(u, a, w) * only_Q * P)
        joint += size * (total - falling[M - a] - falling[M - b] + falling[M - u])
    assert 0 <= abs(raw) <= joint
    return marginal(rows), marginal(cols), divide(joint + raw, 2), divide(joint - raw, 2)


def partitions(n, prefix=(0,)):
    if len(prefix) == n:
        yield prefix
        return
    for x in range(max(prefix) + 2):
        yield from partitions(n, prefix + (x,))


def votes(P, m):
    for s, t, *anchors in permutations(range(len(P)), m + 2):
        a = tuple(P[s] == P[r] for r in anchors)
        b = tuple(P[t] == P[r] for r in anchors)
        yield (a > b) - (a < b)


def direct(u, v):
    products = Counter(a * b for a, b in zip(u, v, strict=True))
    return sum(map(abs, u)), sum(map(abs, v)), products[1], products[-1]


def shape(U):
    return tuple(sorted(Counter(U).values()))


def blocks(U):
    sets = defaultdict(set)
    for s, label in enumerate(U):
        sets[label].add(s)
    return [S for S in sets.values() if len(S) > 1]


def exhaustive(n, m):
    total = perm(n, m + 2)
    score = {P: tuple(votes(P, m)) for P in partitions(n)}
    margins = defaultdict(list)
    for V in score:
        margins[shape(V)].append(V)
    for U, u in score.items():
        F = blocks(U)
        for group in margins.values():
            # Each labelled partition of a given shape has the same orbit weight.
            ratios = []
            sum_raw = sum_joint = 0
            for V in group:
                G = blocks(V)
                A, B, C, D = counts(U, V, m)
                assert (A, B, C, D) == direct(u, score[V])
                R, J = C - D, C + D
                assert J <= min(A, B)
                if A and B:
                    assert (R == max(A, B)) == (U == V)
                    opposite = (len(F) == len(G) == 1 and F[0].isdisjoint(G[0])
                                and len(F[0]) + len(G[0]) == n
                                and max(len(F[0]), len(G[0])) <= m)
                    assert (R == -max(A, B)) == opposite
                    assert bool(J) == (m >= 2 or any(f & g for f in F for g in G))
                sum_raw += R
                sum_joint += J
                if J:
                    ratios.append(Fraction(R, J))
            assert sum_raw == 0 and sum_joint * total == A * B * len(group)
            if A and B:
                bias = abs(sum(ratios) / len(ratios))
                assert bias <= 1 - Fraction(max(A, B), total)
                lower = min(Fraction(2, n), Fraction(4 * m, n * (n - 1)))
                assert max(A, B) >= total * lower


def examples(n, m):
    for r in range(2, n):
        V = tuple(0 if i < r else i for i in range(n))
        ratios = []
        for s in range(n):
            U = tuple(i == s for i in range(n))
            A, _, C, D = counts(U, V, m)
            assert A == 2 * (n - 1) * perm(n - 2, m)
            ratios.append(Fraction(C - D, C + D))
            assert ratios[-1] == (1 if s >= r else -1)
        assert sum(ratios) / n == 1 - Fraction(2 * r, n)


def sign_change():
    U, V = "00001123", "00121230"
    cases = [(120, 108, 12, 24), (912, 908, 216, 224), (4224, 4560, 1448, 1168),
             (13440, 15264, 5576, 3928), (27840, 32160, 12848, 8272),
             (28800, 33120, 14448, 8592)]
    for m, expected in enumerate(cases, 1):
        assert counts(U, V, m) == expected
        assert direct(tuple(votes(U, m)), tuple(votes(V, m))) == expected


def main():
    sign_change()
    for n in range(3, 6):
        for m in range(1, n - 1):
            exhaustive(n, m)
    for n in range(3, 15):
        for m in range(1, n - 1):
            examples(n, m)
    rng = Random(217)
    for n in (6, 7, 8):
        for m in range(1, n - 1):
            for _ in range(5):
                U, V = (tuple(rng.randrange(4) for _ in range(n)) for _ in range(2))
                assert counts(U, V, m) == direct(tuple(votes(U, m)), tuple(votes(V, m)))
    print("Tuple enumeration, table counts, equality cases and permutation means agree.")


if __name__ == "__main__":
    main()
