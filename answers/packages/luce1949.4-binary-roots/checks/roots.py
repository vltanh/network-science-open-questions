"""Independent enumeration and exact rational tests for binary matrix roots."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb


def matrix(n, entry):
    return tuple(tuple(entry(i, j) for j in range(n)) for i in range(n))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def mv(A, v):
    return tuple(dot(row, v) for row in A)


def mul(A, B):
    cols = tuple(zip(*B))
    return tuple(tuple(dot(row, col) for col in cols) for row in A)


def diag(A):
    return tuple(row[i] for i, row in enumerate(A))


def binary(n, directed):
    positions = (permutations if directed else combinations)(range(n), 2)
    positions = tuple(positions)
    for bits in product(range(2), repeat=len(positions)):
        A = [[0] * n for _ in range(n)]
        for (i, j), bit in zip(positions, bits, strict=True):
            A[i][j] = bit
            if not directed:
                A[j][i] = bit
        yield tuple(map(tuple, A))


def kernel(rows, n):
    """Basis of the nullspace by rational row reduction."""
    pivots = {}
    for row in rows:
        v = list(map(Fraction, row))
        for i, w in pivots.items():
            if (a := v[i]):
                v = [x - a * y for x, y in zip(v, w)]
        if not any(v):
            continue
        i = next(i for i, a in enumerate(v) if a)
        pivots[i] = [x / v[i] for x in v]
        if len(pivots) == n:
            return []
    basis = []
    for j in range(n):
        if j in pivots:
            continue
        v = [Fraction(i == j) for i in range(n)]
        for i, row in reversed(pivots.items()):
            v[i] = -dot(row, v)
        basis.append(tuple(v))
    return basis


def tight_square_check(n):
    roots = defaultdict(set)
    for X in binary(n, directed=True):
        B = mul(X, X)
        roots[B].add(X)
    zero = matrix(n, lambda i, j: 0)
    for B, fiber in roots.items():
        d = diag(B)
        gap = sum(map(sum, B)) - dot(d, d)
        assert gap >= 0
        if gap:
            continue
        symmetric = {A for A in fiber if A == tuple(zip(*A))}
        fringe = {N for N in roots[zero] if all(
            not N[i][j] or d[i] == d[j] == 0 for i, j in permutations(range(n), 2)
        )}
        assert fiber == {
            matrix(n, lambda i, j: A[i][j] + N[i][j])
            for A in symmetric for N in fringe
        }
        assert (len(fiber) == 1) == (len(symmetric) == 1 and d.count(0) < 2)


def walks(A):
    v = (1,) * len(A)
    for _ in A:
        yield v
        v = mv(A, v)


def dimension(B, null):
    """Nullity of the homogeneous constraints on undirected off-diagonal entries."""
    n = len(B)
    edges = tuple(combinations(range(n), 2))

    def coefficients(a, b):
        D = matrix(n, lambda i, j: int((i, j) in ((a, b), (b, a))))
        for v in [(1,) * n, diag(B), *null]:
            yield from mv(D, v)
        P = mul(D, B)
        for i, j in edges:
            yield P[i][j] - P[j][i]

    rows = zip(*(coefficients(i, j) for i, j in edges))
    return len(kernel(rows, len(edges)))


def trace_plane(A, u, v):
    w = tuple(y - x * dot(u, v) / dot(u, u) for x, y in zip(u, v))
    return dot(u, mv(A, u)) / dot(u, u) + dot(w, mv(A, w)) / dot(w, w)


def check_linear_system(B, roots, candidates):
    n = len(B)
    A = next(iter(roots))
    null = kernel(B, n)
    residual = kernel([*walks(A), *null], n)
    r, h = len(residual), dimension(B, null)
    forms = [[v[i] * w[i] for j, v in enumerate(residual) for w in residual[j:]]
             for i in range(n)]
    assert h <= len(kernel(forms, comb(r + 1, 2))) <= comb(r, 2)
    solutions = {
        C for C in candidates if mul(C, B) == mul(B, C)
        and all(not any(mv(C, v)) for v in null)
    }
    assert roots <= solutions and len(solutions) <= 2**h
    if r == 2:
        t = trace_plane(A, *residual)
        assert roots == (solutions if not t else {A})
        return t
    return None


def symmetric_check(n):
    fibers, rows = defaultdict(set), defaultdict(set)
    for A in binary(n, directed=False):
        B = mul(A, A)
        fibers[B].add(A)
        rows[diag(B), mv(A, diag(B))].add(A)
    for B, roots in fibers.items():
        check_linear_system(B, roots, rows[diag(B), tuple(map(sum, B))])


def determinant(rows):
    """Integer determinant by the alternating sum over permutations."""
    n = len(rows)
    result = 0
    for perm in permutations(range(n)):
        term = 1
        for i, j in enumerate(perm):
            term *= rows[i][j]
            if not term:
                break
            for index in range(i):
                if perm[index] > j:
                    term = -term
        result += term
    return result


def path_example():
    A = matrix(5, lambda i, j: int(abs(i - j) == 1))
    u, v = (1, 0, 0, 0, -1), (0, 1, 0, -1, 0)
    C = matrix(5, lambda i, j: A[i][j] - u[i] * v[j] - v[i] * u[j])
    B = mul(A, A)
    assert mv(A, u) == v and mv(A, v) == u
    assert C != A and mul(C, C) == B
    assert check_linear_system(B, {A, C}, {A, C}) == 0


def plane_example():
    A = tuple(tuple(map(int, s)) for s in (
        "01110011", "10001111", "10001010", "10000101",
        "01100000", "01010011", "11100100", "11010100",
    ))
    u, v = (1, -1, 0, 0, 0, 0, 0, 0), (0, 0, 1, 1, -1, -1, 0, 0)
    D = matrix(8, lambda i, j: u[i] * v[j] + v[i] * u[j])
    C = matrix(8, lambda i, j: A[i][j] - D[i][j])
    B = mul(A, A)
    assert C != A and all(a in (0, 1) for row in C for a in row)
    assert determinant(A) == 1
    minor = [[w[i] for i in (0, 2, 3, 4, 6, 7)] for w in list(walks(A))[:6]]
    assert determinant(minor) == -4
    assert not kernel(B, 8) and len(kernel(walks(A), 8)) == 2
    assert list(walks(A)) == list(walks(C))
    assert mul(C, C) != B and mul(C, B) == mul(B, C)
    assert dimension(B, []) == 1
    assert check_linear_system(B, {A}, {A, C}) == -2


def singular_powers():
    """Coefficients are in ascending order modulo x^4 - 2x^2 - 2x - 3."""
    A = tuple(tuple(map(int, s)) for s in ("00100", "10011", "01011", "01000", "11000"))
    v = ((0, 1, 1, 0), (0, 1, 0, 1), (0, 0, 1, 1), (1, 0, 1, 0), (2, 1, 1, 0))

    def shift(w):
        a, b, c, d = w
        return 3 * d, a + 2 * d, b + 2 * d, c

    for z in (-3, -1, 1, 3):
        assert z**4 - 2 * z**2 - 2 * z - 3
        # An integral quadratic factorization would have constants z and -3/z.
        b, d = z, -3 // z
        assert (-2) % (d - b)
    assert len(kernel(A, 5)) == 1
    assert determinant(v[:4]) == 2
    assert mv(tuple(zip(*v)), (0, -1, 1, -2, 1)) == (0,) * 4
    assert len({mv(tuple(zip(*v)), w) for w in product(range(2), repeat=5)}) == 2**5
    B = matrix(5, lambda i, j: int(i == j))
    w = v
    for _ in range(6):
        B, w = mul(B, A), tuple(map(shift, w))
        assert mul(B, v) == w
    assert min(map(min, B)) > 0


if __name__ == "__main__":
    for size in range(1, 5):
        tight_square_check(size)
    for size in range(1, 6):
        symmetric_check(size)
    path_example()
    plane_example()
    singular_powers()
    print("Directed fibers, symmetric candidates and exact examples passed.")
