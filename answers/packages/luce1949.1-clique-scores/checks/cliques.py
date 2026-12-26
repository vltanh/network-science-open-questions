"""Maximal cliques from odd walk counts, with exact integer grid arithmetic."""

from fractions import Fraction
from itertools import combinations
from math import comb


def matrix(n, entry):
    return tuple(tuple(entry(i, j) for j in range(n)) for i in range(n))


def identity(n):
    return matrix(n, lambda i, j: int(i == j))


def mul(A, B):
    columns = tuple(zip(*B))
    return tuple(tuple(sum(x * y for x, y in zip(row, col, strict=True))
                       for col in columns) for row in A)


def power(A, k):
    out = identity(len(A))
    while k:
        if k % 2:
            out = mul(out, A)
        k //= 2
        if k:
            A = mul(A, A)
    return out


def grid_divide(A, denominator):
    """Round the quotient to an integer, sending half-integers upward."""
    return tuple(tuple((2 * x + denominator) // (2 * denominator) for x in row) for row in A)


def grid_state(B, p=3):
    """Return the integer numerator and common denominator of the final estimate."""
    q = len(B)
    if not isinstance(p, int) or p < 1 or not p % 2:
        raise ValueError("The exponent must be a positive odd integer.")
    if not all(len(row) == q and all(isinstance(x, int) for x in row) for row in B):
        raise ValueError("The input must be a square integer matrix.")
    if not q:
        return (), 1
    d = p - 1
    k = p * d * (2 * q * q).bit_length()
    D = 1 << (6 * k + (4 * q**3).bit_length())
    b = q**d
    Y = grid_divide(matrix(q, lambda i, j: D * B[i][j]), b)
    Bd = power(B, d)
    Z = grid_divide(matrix(q, lambda i, j: D * Bd[i][j]), b**p)
    denominator = p * D
    for _ in range(k):
        H = matrix(q, lambda i, j: (p + 1) * D * (i == j) - Z[i][j])
        Y = grid_divide(mul(Y, H), denominator)
        Z = grid_divide(mul(Z, power(H, p)), denominator**p)
    return Y, D


def subsets(q):
    for m in range(q + 1):
        yield from combinations(range(q), m)


def block(A, C):
    return sum(A[i][j] for i in C for j in C)


def clique_family(state):
    """List the selected maximal complete sets using zero-based vertex labels."""
    A, D = state
    q = len(A)

    def passes(C):
        m = len(C)
        return block(A, C) > D * (m * (m - 1) - 1)

    return {
        C for C in subsets(q)
        if len(C) >= 3 and passes(C) and
        all(not passes(C + (i,)) for i in range(q) if i not in C)
    }


def cliques(B, p=3):
    """Use B = S^p for a symmetric binary S with zero diagonal."""
    return clique_family(grid_state(B, p))


def graph(q, edges):
    edges = set(edges)
    return matrix(q, lambda i, j: int((i, j) in edges or (j, i) in edges))


def all_graphs(q):
    edges = list(combinations(range(q), 2))
    for bits in range(1 << len(edges)):
        yield graph(q, (e for j, e in enumerate(edges) if bits & (1 << j)))


def expected(S):
    complete = {
        C for C in subsets(len(S)) if len(C) >= 3
        and all(S[i][j] for i, j in combinations(C, 2))
    }
    return {C for C in complete if not any(set(C) < set(H) for H in complete)}


def verify_grid(S, p):
    state = grid_state(power(S, p), p)
    assert clique_family(state) == expected(S)
    A, D = state
    for C in subsets(len(S)):
        assert 4 * abs(block(A, C) - D * block(S, C)) <= 3 * D


def charpoly(A):
    """Coefficients in ascending order by the Newton identities."""
    traces = []
    coeffs = [1]
    M = identity(len(A))
    for k in range(1, len(A) + 1):
        M = mul(M, A)
        traces.append(sum(row[i] for i, row in enumerate(M)))
        value = -sum(a * b for a, b in zip(coeffs, reversed(traces), strict=True))
        assert value % k == 0
        coeffs.append(value // k)
    return tuple(reversed(coeffs))


def shifted(coeffs, a, i):
    """Coefficient of u^i after t = a + u."""
    return sum(c * comb(j, i) * a**(j - i) for j, c in enumerate(coeffs) if j >= i)


def verify_residues(S, p, spectrum):
    """Exact border determinant formula for integral spectra, with multiplicities."""
    q = len(S)
    B = power(S, p)
    base = charpoly(B)
    assert sum(spectrum.values()) == q
    for C in subsets(q):
        H = tuple(row + (int(i in C),) for i, row in enumerate(B))
        H += (tuple(int(i in C) for i in range(q)) + (0,),)
        border = charpoly(H)
        score = Fraction(0)
        for s, m in spectrum.items():
            a = s**p
            assert all(shifted(base, a, j) == 0 for j in range(m))
            assert all(shifted(border, a, j) == 0 for j in range(m - 1))
            residue = Fraction(-shifted(border, a, m - 1), shifted(base, a, m))
            assert residue >= 0
            score += s * residue
        assert score == block(S, C)


def verify_small_radii():
    for q, gap in [(3, 3), (4, 2)]:
        values = [(power(S, 3), expected(S)) for S in all_graphs(q)]
        pairs = ((A, B) for (A, X), (B, Y) in combinations(values, 2) if X != Y)
        assert min(max(abs(x - y) for row, col in zip(A, B) for x, y in zip(row, col))
                   for A, B in pairs) == gap


def verify_noise():
    edges = [(0, i) for i in range(1, 5)]
    X = graph(5, edges + [(1, 2), (3, 4)])
    Y = graph(5, edges + [(1, 3), (2, 4)])
    assert power(X, 2) == power(Y, 2)
    assert (0, 1, 2) in expected(X) - expected(Y)
    for p in (1, 3, 5, 13):
        B, C = power(X, p), power(Y, p)
        assert all(B[i][j] - C[i][j] == X[i][j] - Y[i][j]
                   for i in range(5) for j in range(5))


def verify_small():
    """The principal square and cube and both full diagonals agree."""
    X, Y = [graph(7, [(int(a) - 1, int(b) - 1) for a, b in pairs.split()]) for pairs in (
        "12 13 14 15 16 17 23 25 34 46 47 56 57",
        "12 13 14 15 16 17 24 26 35 37 45 47 56",
    )]
    C = (0, 1, 2)
    assert C in expected(X) - expected(Y) and not Y[1][2]
    for k in (2, 3):
        A, B = power(X, k), power(Y, k)
        assert all(A[i][i] == B[i][i] for i in range(7))
        assert all(A[i][j] == B[i][j] for i in C for j in C)
    verify_grid(X, 3)
    verify_grid(Y, 3)
    for extra in (1, 3, 9):
        def joined(G, count):
            return matrix(len(G) + count, lambda i, j:
                          G[i][j] if max(i, j) < len(G) else int(i != j))

        left, right = joined(X, extra), joined(Y, extra)
        labels = C + tuple(range(7, 7 + extra))
        assert all(left[i][j] for i, j in combinations(labels, 2))
        assert all(any(not left[i][j] for j in labels) for i in range(3, 7))
        assert not right[1][2]
        for k in (2, 3):
            A, B = power(left, k), power(right, k)
            assert all(A[i][i] == B[i][i] for i in range(7 + extra))
            assert all(A[i][j] == B[i][j] for i in labels for j in labels)


def verify_local(extra):
    """The cube within a candidate set does not detect a missing edge."""
    q = 22 + extra
    offsets = (0, 1, 2, 3, 5)
    for target in (4, 5):
        assert sum((a - b + c) % 11 == target for a in offsets
                   for b in offsets for c in offsets) == 12
    edges = [(i, 11 + (i + a) % 11) for i in range(11) for a in offsets]
    edges += [(i, j) for j in range(22, q) for i in range(j)]
    X = graph(q, edges)
    perm = list(range(q))
    perm[15], perm[16] = perm[16], perm[15]
    Y = matrix(q, lambda i, j: X[perm[i]][perm[j]])
    C = (0, 16) + tuple(range(22, q))
    assert all(X[i][j] for i, j in combinations(C, 2))
    assert all(any(not X[i][j] for j in C) for i in range(q) if i not in C)
    assert not Y[0][16]
    B, T = X, Y
    for k in range(1, 9):
        for i in range(q):
            assert B[i][i] == T[i][i] and sorted(B[i]) == sorted(T[i])
        if k == 3 or not k % 2:
            assert all(B[i][j] == T[i][j] for i in C for j in C)
        B, T = mul(B, X), mul(T, Y)


if __name__ == "__main__":
    for q in range(6):
        for S in all_graphs(q):
            verify_grid(S, 3)
            if q < 5:
                verify_grid(S, 1)
                verify_grid(S, 5)
    two_triangles = graph(7, [*combinations(range(3), 2), *combinations(range(3, 6), 2)])
    for exponent in (3, 5):
        verify_residues(two_triangles, exponent, {2: 2, -1: 4, 0: 1})
        verify_grid(two_triangles, exponent)
    verify_small_radii()
    verify_noise()
    verify_small()
    for extra in (1, 2, 5):
        verify_local(extra)
    print("Clique tests, dyadic scores, residues and counterexamples passed.")
