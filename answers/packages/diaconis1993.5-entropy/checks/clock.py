"""Exact comparison checks and numerical semigroup tests for finite exclusion."""

from collections import Counter, deque
from fractions import Fraction as F
from itertools import combinations
from math import comb, exp, factorial, log


def congestion(n, edges):
    # Breadth-first paths for ordered pairs. A loop contributes to degree only.
    N = [set() for _ in range(n)]
    for i, j in edges:
        N[i].add(j)
        N[j].add(i)
    loads = Counter()
    for x in range(n):
        path = {x: []}
        pending = deque([x])
        while pending:
            y = pending.popleft()
            for z in sorted(N[y]):
                if z not in path:
                    pending.append(z)
                    path[z] = path[y] + [(y, z)]
        if len(path) < n:
            return None
        for steps in path.values():
            for edge in steps:
                loads[edge] += len(steps)
    return max(loads.values()), [len(row) for row in N]


def laplacian(states, edges):
    index = {A: i for i, A in enumerate(states)}
    L = [[0]*len(states) for _ in states]
    for i, A in enumerate(states):
        for x, y in edges:
            if (x in A) != (y in A):
                j = index[A ^ {x, y}]
                L[i][j] -= 1
                L[i][i] += 1
    return L


def product(A, B):
    cols = list(zip(*B))
    return [[sum(a*b for a, b in zip(row, col)) for col in cols] for row in A]


def positive_semidefinite(A):
    # Exact Schur complements. A zero diagonal forces the entire row to vanish.
    n = len(A)
    for i in range(n):
        pivot = A[i][i]
        assert pivot >= 0
        if not pivot:
            assert not any(A[i][i:])
        else:
            for j in range(i+1, n):
                f = A[j][i]/pivot
                for k in range(i+1, n):
                    A[j][k] -= f*A[i][k]


def heat(L, t):
    # Uniformization on a short interval, followed by matrix squaring.
    n = len(L)
    rate = max(row[i] for i, row in enumerate(L))
    count = 0
    while t*rate > 1:
        t /= 2
        count += 1
    z = t*rate
    step = [[float(i == j)-float(x/rate) for j, x in enumerate(row)]
            for i, row in enumerate(L)]
    term = [[exp(-z)*int(i == j) for j in range(n)] for i in range(n)]
    result = [row[:] for row in term]
    for k in range(1, 23):
        term = [[v*z/k for v in row] for row in product(term, step)]
        for out, row in zip(result, term):
            for j, value in enumerate(row):
                out[j] += value
    for _ in range(count):
        result = product(result, result)
    assert all(abs(sum(row)-1) < 3e-9 for row in result)
    return result


def trace(n, r):
    return sum((comb(n, j)-(comb(n, j-1) if j else 0))*n**(-j*(n-j+1)/n)
               for j in range(min(r, n-r)+1))


def compare_clock(L, M, n, r, original):
    # L is the reference Laplacian in scaled time.
    d = len(L)
    pi = [x/sum(M) for x in M]
    A = [[x/m for x in row] for row, m in zip(L, M)]
    if original:
        assert original == A
    assert all(pi[i]*A[i][j] == pi[j]*A[j][i] for i in range(d) for j in range(d))
    s = log(n)/2
    base = heat(L, s)
    for u in (0.5, 1.25):
        P = heat(A, s+u)
        for ref, row in zip(base, P):
            mass = d*sum(x*x for x in ref)
            assert mass <= trace(n, r) + 3e-9
            chi2 = sum((x-float(y))**2/float(y) for x, y in zip(row, pi))
            assert chi2 <= exp(-2*u)*mass + 3e-8
            tv = sum(abs(x-float(y)) for x, y in zip(row, pi))/2
            assert tv <= exp(0.5-u)+3e-9
            if n == 2 and original and M == [1, 1]:
                assert abs(tv-exp(-s-u)/2) < 1e-10


def check(n, edges):
    info = congestion(n, edges)
    if info is None:
        return
    delta, degrees = info
    for r in range(1, n):
        states = list(map(frozenset, combinations(range(n), r)))
        G = laplacian(states, edges)
        K = laplacian(states, list(combinations(range(n), 2)))
        assert product(G, K) == product(K, G)
        positive_semidefinite([[F(delta*x-y) for x, y in zip(row, col)]
                               for row, col in zip(G, K)])
        D = [sum(degrees[i] for i in S) for S in states]
        M = [F(d, max(D)) for d in D]
        tau = F(delta*max(D), n)
        original = [[tau*x/d for x in row] for row, d in zip(G, D)]
        L = [[F(delta*x, n) for x in row] for row in G]
        compare_clock(L, M, n, r, original)
        if n == 5 and r == 2:
            extreme = [F(1, 10**(i % 4)) for i in range(len(states))]
            compare_clock(L, extreme, n, r, None)


def examples():
    for n in (2, 3, 4):
        all_edges = list(combinations(range(n), 2))
        for size in range(n-1, len(all_edges)+1):
            for edge_set in combinations(all_edges, size):
                check(n, edge_set)
    n = 5
    path = [(j, j+1) for j in range(n-1)]
    check(n, path)
    check(n, path+[(0, 0), (4, 4)])
    check(n, [(0, j) for j in range(1, n)])
    check(n, path+[(0, 2), (0, 3), (1, 3)])
    check(n, list(combinations(range(n), 2)))
    assert sum(abs(p-F(1, 3)) for p in (F(1, 4), F(1, 2), F(1, 4)))/2 == F(1, 6)
    assert all((2*j)**(j-1) <= factorial(j)**2 for j in range(1, 9))
    assert 9*18**8 <= factorial(9)**2
    for n in range(2, 250):
        assert trace(n, n//2) < 4*exp(1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    examples()
    print("Exact form comparisons and numerical clock checks passed.")
