"""Reproduce edge-flow identities, lattice tests and the boundary of (1)."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, exp, log, sqrt


def dot(a, b):
    return sum(i * j for i, j in zip(a, b, strict=True))


def normalize(a):
    return [i / sum(a) for i in a]


def poisson(P, pi, f):
    X = range(len(P))
    rows = [[(x == y) - P[x][y] + pi[y] for y in X] + [f[x]] for x in X]
    for i in X:
        j = next(j for j in X if j >= i and rows[j][i])
        rows[j], rows[i] = rows[i], rows[j]
        rows[i] = [v / rows[i][i] for v in rows[i]]
        for x in X:
            if x != i:
                rows[x] = [v - rows[x][i] * w for v, w in zip(rows[x], rows[i])]
    g = [row[-1] for row in rows]
    assert dot(pi, g) == 0
    assert all(g[x] - dot(P[x], g) == f[x] for x in X)
    return g


def check_flow(P, pi, A):
    X = range(len(P))
    p = dot(pi, A)
    f = [u - p for u in A]
    g = poisson(P, pi, f)
    a = [g[x] + dot(P[x], g) for x in X]
    V = dot(pi, [f[x] * a[x] for x in X])
    H = max(abs(g[x] + g[y]) for x in X for y in X if P[x][y])
    R = [dot(P[x], [v * v for v in g]) - dot(P[x], g)**2 for x in X]
    assert 0 <= V == dot(pi, R) <= H
    alternating = all(A[x] != A[y] for x in X for y in X if P[x][y])
    assert (V == 0) == (alternating or p in (0, 1))
    if not V:
        return V, H
    for rho in (F(1, 2), F(19, 20)):
        t = rho / H
        mu = [pi[x] * (1 + t * a[x]) for x in X]
        Q = [[P[x][y] * (1 + t * (g[x] + g[y])) / (1 + t * a[x])
              for y in X] for x in X]
        assert sum(mu) == 1 and min(mu) > 0 and dot(mu, f) == t * V
        for x in X:
            assert sum(Q[x]) == 1
            assert all(mu[x] * Q[x][y] == mu[y] * Q[y][x] for y in X)
            assert all((Q[x][y] > 0) == (P[x][y] > 0) for y in X)
            drift = dot(Q[x], g) - dot(P[x], g)
            assert drift == t * R[x] / (1 + t * a[x])
            d = sum(Q[x][y] * log(Q[x][y] / P[x][y]) for y in X if P[x][y])
            assert -1e-12 <= d <= t * drift / (1 - rho) + 1e-12
    return V, H


def check_counts(P, pi, A, q, V):
    X = range(len(P))
    paths = {(x, 0): q[x] for x in X if q[x]}
    for n in range(1, 7):
        next_paths = {}
        for (x, j), u in paths.items():
            for y in X:
                if P[x][y]:
                    key = y, j + A[y]
                    next_paths[key] = next_paths.get(key, 0) + u * P[x][y]
        paths = next_paths
        law = [F(0)] * (n + 1)
        for (_, j), u in paths.items():
            law[j] += u
        assert sum(law) == 1
        if not V and 0 < sum(A) < len(P):
            assert law[(n+1)//2] == (1 - dot(q, A) if n % 2 else 1)
        M = max(j for j, u in enumerate(law) if u)
        for s in (0, 1, 40):
            tilt = [float(u) * exp(s * (j - M)) for j, u in enumerate(law)]
            v = normalize(tilt)
            m = sum(j * u for j, u in enumerate(v))
            var = sum(u * (j - m)**2 for j, u in enumerate(v))
            for k in range(n + 2):
                r = m - k + 1
                if r <= 0 or 1 - var / r**2 <= 0:
                    assert k > M or s < 40
                    continue
                bound = sum(tilt) * exp(s * (M - m - r)) * (1 - var / r**2)
                assert 0 < bound <= sum(law[k:]) + 1e-12


def graphs():
    for size in range(2, 5):
        X = range(size)
        edges = list(combinations(X, 2))
        for chosen in product(range(2), repeat=len(edges)):
            W = [[F(0)] * size for _ in X]
            for (x, y), bit in zip(edges, chosen):
                W[x][y] = W[y][x] = F(bit)
            S = {0}
            for _ in X:
                S |= {y for x in S for y in X if W[x][y]}
            if len(S) == size:
                yield W
    yield [[F(x) for x in row] for row in
           [[0, 17, 0, 0], [17, 0, 1, 0], [0, 1, 0, 13], [0, 0, 13, 0]]]
    yield [[F(x) for x in row] for row in [[3, 1, 0], [1, 0, 2], [0, 2, 5]]]


def product_example():
    X = list(product(range(2), repeat=3))
    for epsilon in (F(1, 2), F(1, 32)):
        P = [[F(k != z, 2) * (epsilon / 2 if i != x else 1 - epsilon / 2)
              for x, _, z in X] for i, _, k in X]
        pi = [F(1, 8)] * len(X)
        for col, expected in enumerate(((2 - epsilon)/(4 * epsilon), F(1, 4), 0)):
            V, _ = check_flow(P, pi, [x[col] for x in X])
            assert V == expected


def boundary():
    # A fair sign resampled independently and a deterministic alternating sign.
    # The occupation count of the first sign is binomial under every start.
    X = list(product(range(2), repeat=2))
    P = [[F(k != z, 2) for _, z in X] for _, k in X]
    pi = [F(1, 4)] * 4
    V, H = check_flow(P, pi, [i for i, _ in X])
    assert V == F(1, 4) and H == 1
    delta = V / (4 * H)
    t = 2 * delta / V
    rho = t * H
    assert rho == F(1, 2)
    epsilon = 1
    b = epsilon * (1 - rho) / (1 + rho)
    for q in (pi, [F(1), F(0), F(0), F(0)], [F(1, 2), F(0), F(1, 2), F(0)]):
        N2 = sum(i**2 / j for i, j in zip(q, pi))
        n = int(12 * N2 / (epsilon * delta**2))
        assert n * epsilon * delta**2 == 12 * N2
        eta2 = N2 / (1 - rho) * F(1, 2) / (n * b * delta**2)
        assert eta2 == F(1, 4)
        assert sqrt(3) + 3 * sqrt(2) <= 6
        K = 2 * t * (n * t * V + 6 * sqrt(N2) / epsilon)
        assert K <= 10 * n * delta**2 / V
        # Retain the initial bias in the row entropy sum. Under Q the
        # conditional probabilities of sign one are 2/3 and 3/5.
        tilted = (2 / 3, 3 / 5)
        d = [r * log(2*r) + (1-r) * log(2*(1-r)) for r in tilted]
        pos = float(q[2] + q[3])
        D = 0.
        for _ in range(n):
            D += (1-pos) * d[0] + pos * d[1]
            pos = (1-pos) * tilted[0] + pos * tilted[1]
        mu = [F(3, 16)] * 2 + [F(5, 16)] * 2
        Nhat = sqrt(sum(i**2 / j for i, j in zip(q, mu)))
        Kt = t / (1-rho) * (n*t*V + 2*Nhat*(0.5 + sqrt(15)/8/b))
        assert D <= Kt <= K
        k = int(n * (F(1, 2) + delta))
        # A single exact binomial atom already gives a sufficient lower bound.
        assert log(comb(n, k)) - n * log(2) >= -20 * n * delta**2 / V - log(4)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without optimization so that assertions are active")
    for W in graphs():
        pi = normalize([sum(row) for row in W])
        P = [normalize(row) for row in W]
        for A in product(range(2), repeat=len(P)):
            V, _ = check_flow(P, pi, A)
            for q in (pi, [F(i == 0) for i in range(len(P))]):
                check_counts(P, pi, A, q, V)
    product_example()
    boundary()
    print("Occupation bounds and boundary checks passed")
