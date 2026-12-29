"""Symmetric score thresholds, ideal inversion, and disjoint row witnesses."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import log, sqrt


def edges(n):
    return combinations(range(n), 2)


def table(n, f):
    a = [[0] * n for _ in range(n)]
    for i, j in edges(n):
        a[i][j] = a[j][i] = f(i, j)
    return a


def centered(a):
    n = len(a)
    r = list(map(sum, a))
    q = F(sum(r), n - 1)
    return table(n, lambda i, j: a[i][j] - (r[i] + r[j] - q) / (n - 2))


def components(n, keep):
    ids = list(range(n))
    for i, j in edges(n):
        if keep(i, j):
            u, v = ids[i], ids[j]
            ids = [u if t == v else t for t in ids]
    return tuple(ids.index(t) for t in ids)


def thresholds(z, lower, upper):
    """The finest partition and the exclusive upper bound for the low cutoff."""
    n = len(z)
    p = components(n, lambda i, j: z[i][j] >= upper)
    bound = min((z[i][j] for i, j in edges(n) if p[i] == p[j]), default=float('inf'))
    return (p if lower < min(bound, upper) else None), bound


def alt(z, i, j, k, l):
    return z[i][k] - z[j][k] - z[i][l] + z[j][l]


def blocks(n):
    if n == 0:
        yield ()
        return
    for p in blocks(n - 1):
        for j in sorted(set(p) | {n - 1}):
            yield p + (j,)


def ideal(p):
    return table(len(p), lambda i, j: int(p[i] == p[j]))


def invert(z):
    """All partitions for data within 1/8 of an ideal normalized array."""
    n = len(z)
    tests = list(permutations(range(n), 4))
    target = tuple(round(alt(z, *w)) for w in tests)
    for p in blocks(n):
        a = ideal(p)
        if all(alt(a, *w) == v for w, v in zip(tests, target)):
            yield p


def stable(z):
    """No singletons, entry error strictly below one quarter."""
    n = len(z)
    def keep(i, j):
        return all(abs(alt(z, i, j, k, l)) <= 1 for k, l in
                   combinations(set(range(n)) - {i, j}, 2))
    return components(n, keep)


def witness(z, i, j, k, l):
    rem = set(range(len(z))) - {i, j, k, l}
    d = [z[i][s] - z[j][s] for s in rem]
    e = [z[k][s] - z[l][s] for s in rem]
    return sum(a * b for a, b in zip(d, e)) - F(sum(d) * sum(e), len(rem))


def sample(z, alpha=0.05):
    """Use normalized smoothed scores. The logarithmic cutoff uses floating point."""
    n = len(z)
    if n < 5 or not 0 < alpha < 1:
        raise ValueError("Need n > 4 and risk between zero and one")
    b = sqrt(8 * (n - 4) * log(2 * n**4 / alpha))
    def keep(i, j):
        return all(abs(witness(z, i, j, k, l)) <= b for k, l in
                   combinations(set(range(n)) - {i, j}, 2))
    return components(n, keep)


def check():
    p = (0, 0, 0, 3, 3, 3, 6, 6)
    z = table(8, lambda i, j: (69857 if i >= 6 else 67025) if p[i] == p[j]
              else (-14434 if j >= 6 else -28384))
    assert thresholds(z, -14434, 67025) == (p, 67025)
    assert thresholds(z, -28384, -14434)[0] is None
    for n in range(4, 8):
        groups = defaultdict(set)
        for p in blocks(n):
            z = centered(ideal(p))
            assert not any(map(sum, z))
            groups[tuple(z[i][j] for i, j in edges(n))].add(p)
            sizes = sorted(Counter(p).values())
            if sizes[0] >= 2:
                assert stable(z) == p
            if len(sizes) > 1 and sizes[-1] > 1:
                lo = max(z[i][j] for i, j in edges(n) if p[i] != p[j])
                hi = min(z[i][j] for i, j in edges(n) if p[i] == p[j])
                assert (lo < hi) == (2*sizes[-1] < n - 2 + sizes[0] + sizes[1])
        for values, part in groups.items():
            assert len(part) == n + 2 if not any(values) else len(part) in (1, 2)
            if n <= 5:
                assert set(invert(centered(ideal(next(iter(part)))))) == part
    for t in range(2, 15):
        half = centered(table(2*t, lambda i, j: int(i >= t)))
        split = centered(table(2*t+2, lambda i, j: int(i < t <= j < 2*t)))
        assert max(abs(x) for r in half for x in r) == F(t, 4*t-2)
        assert max(abs(x) for r in split for x in r) == F(t+1, 2*t+1)
    for bits in product((0, 1), repeat=8):
        a = table(6, lambda i, j: bits[2*i+j-4] if i < 4 <= j else 0)
        assert witness(a, 0, 1, 2, 3) == witness(centered(a), 0, 1, 2, 3)
    assert sample(centered(ideal((0, 0, 0, 3, 3, 3)))) == (0,) * 6
    print("Thresholds, ideal inversion, radii and witness checks passed.")


if __name__ == "__main__":
    check()
