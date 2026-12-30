"""Numerical bisection enumeration and rational checks of the large examples."""
from fractions import Fraction as F
from itertools import combinations

import numpy as np


def edge(Q, i, j, weight):
    Q[i, i] += weight
    Q[j, j] += weight
    Q[i, j] -= weight
    Q[j, i] -= weight


def split(Q, first, last, cap):
    """Assign distinct small shifts on the remaining subspace, last shifted most."""
    n = len(Q)
    U, _ = np.linalg.qr(np.column_stack(first + [last]), mode="complete")
    chosen = np.roll(U[:, len(first):], -1, axis=1)
    k = chosen.shape[1]
    Q += (chosen * (cap * np.arange(1, k + 1) / (k + 1))) @ chosen.T
    assert np.all(Q[np.triu_indices(n, k=1)] < 0)


def signs(n):
    sets = list(combinations(range(1, n), n // 2 - 1))
    S = -np.ones((len(sets), n))
    for row, subset in zip(S, sets):
        row[[0, *subset]] = 1
    return S


def costs(Q, S):
    n = len(Q)
    assert np.allclose(Q.sum(axis=1), 0)
    eig, U = np.linalg.eigh(Q)
    assert np.all(np.diff(eig) > 1e-8)
    C = np.sum((S @ Q) * S, axis=1) / 4
    Z = (S @ U) ** 2 / 4
    assert np.allclose(Z @ eig, C)
    prior_lower, prior_upper = -1, np.inf
    for d in range(1, n):
        lower = Z[:, :d] @ eig[:d] + Z[:, d:].sum(axis=1) * eig[d]
        upper = Z[:, :d] @ eig[:d] + Z[:, d:].sum(axis=1) * eig[-1]
        assert prior_lower <= lower.min() + 1e-8
        assert prior_upper >= upper.min() - 1e-8
        assert np.all(lower <= C + 1e-8) and np.all(C <= upper + 1e-8)
        assert np.allclose(n * eig[-1] / 4 - Z[:, :d] @ (eig[-1] - eig[:d]), upper)
        prior_lower, prior_upper = lower.min(), upper.min()
    assert np.allclose(C, upper)
    return eig, Z, C


def winners(values):
    return values <= values.min() + 1e-8


def max_sum(n, W):
    S = signs(n)
    Q = np.eye(n) - np.ones((n, n)) / n
    edge(Q, 0, 1, W)
    for j in range(2, n):
        for i in range(2):
            edge(Q, i, j, 1)
    m = n - 2
    r = np.r_[0, 0, np.tile([1, -1], m // 2)]
    if n > 4:
        split(Q, [*np.eye(n)[:2], np.ones(n), r], np.eye(n)[2], 1 / (2 * n))
    eig, Z, C = costs(Q, S)
    assert C.min() <= n / 4 + n + 1 / 8
    for d in range(2, n - 1):
        for weights in (eig[-1] - eig[1:d], np.ones(d - 1), 1 / eig[1:d]):
            best = winners(-Z[:, 1:d] @ weights)
            assert np.all(S[best, 0] != S[best, 1])
            assert C[best].min() >= W


def min_sum(n, eps):
    S = signs(n)
    m = n // 2
    x = np.r_[np.ones(m), -np.ones(m)]
    Q = eps * (np.eye(n) - np.ones((n, n)) / n)
    for i, j in combinations(range(n), 2):
        if x[i] == x[j]:
            edge(Q, i, j, 1)
    y = np.tile([1, -1], m)
    split(Q, [np.ones(n), x], y, eps / (2 * n))
    eig, Z, C = costs(Q, S)
    assert np.isclose(C.min(), n * eps / 4)
    for d in range(2, n):
        assert C[winners(Z[:, :d] @ eig[:d])].min() >= 1


def loose_shift(W):
    Q = np.zeros((4, 4))
    for j, weight in enumerate((W, 1, W)):
        edge(Q, j, j + 1, weight)
    eig, Z, C = costs(Q, signs(4))
    assert np.isclose(C.min(), 1)
    assert np.allclose(C[winners(C + (100 * W**4 - eig[-1]) * Z[:, -1])], 2 * W)


def profiles(q):
    p = 400 * q**3
    assert q + 1 - F(2, p) + F(q-1, q+5) - F(1, q-4) >= q + F(7, 4)
    assert 1 + F(4, p**2) * (1 + F(p, q**2)) + F(q-1, q**2) + F(1, (q-4)**2) <= 4
    error = F(8, q**2)
    assert F(4, q*(q-4)) + F(1, q*(q-1)) + F(2*(q+2), p*q) <= error
    assert 1 - F(4*q, 4*q+3) >= F(1, 2*q)
    assert F(1, 2*q) - error >= F(1, 4*q)
    assert (p + 1 - q - 6) / F(4) >= 80 * q**3
    assert F(80*q**3, 16*q**2) > q + 2 + 3*p*error**2
    assert 3*p*error**2 < 1
    p = (10*q)**4
    assert 1 + F(16*q, 100) < q
    assert F(p - q - 5, 4) >= F(p, 5)
    assert q + 2 + F(8*q*(q+1), 100) + 3*p*error**2 < q**2
    assert F(p, 80*q**2) == 125*q**2


if __name__ == "__main__":
    for n in range(4, 13, 2):
        for W in (40, 400):
            max_sum(n, W)
        for eps in (0.01, 0.001):
            min_sum(n, eps)
    for W in (2, 8, 32):
        loose_shift(W)
    for q in (100000, 100100, 1000000):
        profiles(q)
    print("Bisections and parameter bounds passed.")
