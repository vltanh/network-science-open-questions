"""Finite checks for the allocation and its realization in Euclidean space."""

from itertools import combinations_with_replacement, combinations, product
from math import isclose, sqrt


def close(a, b):
    assert isclose(a, b, abs_tol=2e-10, rel_tol=2e-10), (a, b)


def constant(n, j):
    s = sqrt(j * (j + 1))
    return (n + s) / sqrt(n * (n + 2 * j + 2 * s))


def allocate(scores, m):
    t = [0] * len(scores)
    for _ in range(m):
        i = max(range(len(t)), key=lambda i: scores[i] / (sqrt(t[i] + 1) + sqrt(t[i])))
        t[i] += 1
    return tuple(t)


def allocations(n, m):
    if n == 1:
        yield (m,)
    else:
        for k in range(m + 1):
            for suffix in allocations(n - 1, m - k):
                yield (k, *suffix)


def value(scores, t):
    return sum(p * sqrt(k) for p, k in zip(scores, t))


def allocation_checks():
    for n in range(1, 7):
        bound = min(constant(n, j) for j in range(n))
        assert bound >= sqrt(3) / 2 - 1e-12
        vectors = list(combinations_with_replacement(range(4), n))
        vectors.extend((sqrt(j) + sqrt(j + 1),) + (1,) * (n - 1) for j in range(n))
        for m in sorted({0, 1, n // 2, n, n + 1}):
            candidates = list(allocations(n, m))
            for p in vectors:
                a = value(p, allocate(p, m))
                close(a, max(value(p, s) for s in candidates))
                norm = sum(x * x for x in p)
                assert a * a + 1e-10 >= (m - n / 4) * norm
                if m == n:
                    assert a * a + 1e-10 >= bound * bound * n * norm
            if m == n:
                for j, p in enumerate(vectors[-n:]):
                    close(value(p, allocate(p, n)) / sqrt(n * sum(x*x for x in p)),
                          constant(n, j))
    for n in [8, 31, 100, 1023, 4096]:
        c = min(constant(n, j) for j in range(n))
        assert sqrt(3) / 2 <= c <= sqrt(3) / 2 + 1/n
        print(f"n={n}, list constant {c:.12f}")


def dot(u, v):
    assert len(u) == len(v)
    return sum(a*b for a, b in zip(u, v))


def copy_checks():
    h = (1., 0., 0.)
    root = sqrt(.5)
    u = [(root, root, 0.), (root, -root, 0.), (0., 0., 1.),
         (root, 0., root), (root, 0., root)]
    scores = [dot(h, v) for v in u]
    for t in product(range(4), repeat=len(u)):
        labels = [(i, j) for i, r in enumerate(t) for j in range(r)]
        copies = [
            tuple(x / sqrt(t[i]) for x in u[i])
            + tuple(float((i, j) == (k, r)) - float(i == k)/t[i] for k, r in labels)
            for i, j in labels
        ]
        total = tuple(map(sum, zip(*copies))) if copies else (0., 0., 0.)
        close(total[0], value(scores, t))
        for a, v in enumerate(copies):
            close(dot(v, v), 1)
            i = labels[a][0]
            for b in range(a):
                j = labels[b][0]
                close(dot(v, copies[b]), 0 if i == j else dot(u[i], u[j])/sqrt(t[i] * t[j]))
        for ids in combinations(range(len(copies)), 4):
            assert any(abs(dot(copies[a], copies[b])) < 1e-12 for a, b in combinations(ids, 2))


if __name__ == "__main__":
    allocation_checks()
    copy_checks()
    print("Greedy, extremal scores and orthogonal copies passed.")
