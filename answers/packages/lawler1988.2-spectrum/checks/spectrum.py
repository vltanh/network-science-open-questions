"""Exact checks of finite cut ratios, inverse traces and forgetting times."""
from fractions import Fraction as F
from itertools import product
from math import comb


def matrix(n, entry):
    return [[F(entry(i, j)) for j in range(n)] for i in range(n)]


def unit(n):
    return matrix(n, lambda i, j: i == j)


def multiply(A, B):
    columns = list(zip(*B))
    return [[sum(x * y for x, y in zip(row, col)) for col in columns] for row in A]


def inverse(A):
    n = len(A)
    B = [a + b for a, b in zip(A, unit(n))]
    for k in range(n):
        i = next(i for i in range(k, n) if B[i][k])
        B[k], B[i] = B[i], B[k]
        B[k] = [x / B[k][k] for x in B[k]]
        for i in range(n):
            if i != k and B[i][k]:
                B[i] = [x - B[i][k] * y for x, y in zip(B[i], B[k])]
    return [row[n:] for row in B]


def trace(A):
    return sum(row[i] for i, row in enumerate(A))


def characteristic(A):
    """Descending coefficients by Newton's identities."""
    n = len(A)
    B = unit(n)
    coefficients, traces = [F(1)], []
    for k in range(1, n + 1):
        B = multiply(B, A)
        traces.insert(0, trace(B))
        coefficients.append(-sum(x * y for x, y in zip(coefficients, traces)) / k)
    return coefficients


def inspect(P, pi=None, time=None):
    n = len(P)
    assert all(min(row) >= 0 and sum(row) == 1 for row in P)
    J = matrix(n, lambda i, j: (i == j) - P[i][j])
    if pi is None:
        H = inverse(matrix(n, lambda i, j: J[i][j] + F(1, n)))
        pi = [sum(column) / n for column in zip(*H)]
    assert sum(pi) == 1 and min(pi) > 0 and multiply([pi], P) == [pi]
    H = inverse(matrix(n, lambda i, j: J[i][j] + pi[j]))
    G = matrix(n, lambda i, j: H[i][j] - pi[j])
    assert multiply(J, G) == matrix(n, lambda i, j: (i == j) - pi[j])
    assert all(sum(row) == 0 for row in G)
    assert all(G[j][j] > G[i][j] for i in range(n) for j in range(n) if i != j)
    poly = characteristic(J)
    assert poly[-1] == 0 and poly[-2] != 0
    assert trace(G) == -poly[-3] / poly[-2] and trace(J) == -poly[1]
    if time is not None:
        assert poly == [(-1)**i * comb(n - 1, i) for i in range(n)] + [0]
        A = unit(n)
        for _ in range(time):
            assert A != [pi] * n
            A = multiply(A, P)
        assert A == [pi] * n

    cuts = []
    for mask in range(1, 1 << (n - 1)):
        side = [i for i in range(n) if mask >> i & 1]
        other = [i for i in range(n) if i not in side]
        mass = sum(pi[i] for i in side)
        out = sum(pi[i] * P[i][j] for i in side for j in other)
        assert out == sum(pi[j] * P[j][i] for i in side for j in other)
        f = [sum(row[j] for j in side) for row in G]
        span = max(f) - min(f)
        assert mass * (1 - mass) <= span * out
        assert span <= trace(G) and (n == 2 or span < trace(G))
        cuts.append((out, out / (mass * (1 - mass)), out / min(mass, 1 - mass)))
    flow, k, phi = map(min, zip(*cuts))
    assert trace(J) >= (n - 1) * k
    assert trace(G) * k >= 1 and (trace(G) * k == 1) == (n == 2)
    return flow, k, phi


def ages():
    for d in range(1, 7):
        for r in (F(1, 9), F(1, 2), F(3, 4), F(999, 1000)):
            P = matrix(d + 1, lambda i, j: (1 - r) * (j == 0) + r * (j == min(i + 1, d)))
            pi = [(1 - r) * r**i for i in range(d)] + [r**d]
            _, k, _ = inspect(P, pi, d)
            assert 1 / k == sum(r**i for i in range(d))
            assert k == (1 - r) / (1 - pi[-1])
        pi = [F(1, d + 1)] * (d + 1)
        assert inspect([pi] * (d + 1), pi, 1)[1] == 1


def clocks():
    for d, ell in product(range(1, 6), repeat=2):
        n = d + ell
        pi = [F(1, n)] * n
        r = F(ell, ell + 1)
        # Build the stochastic shift and recover the reset from column deficits.
        S = matrix(n, lambda i, j: (i + 1 == j) if i + 1 < d else F(j >= d, ell))
        c = [(1 - r * sum(col)) / n for col in zip(*S)]
        P = matrix(n, lambda i, j: r * S[i][j] + c[j])
        flow, k, phi = inspect(P, pi, d)
        assert flow == r / n
        if d <= ell <= d + 1:
            assert k == F(n, d * (ell + 1)) and phi == r / d <= F(2, n)
            t = F(2, 3)
            mixed = matrix(n, lambda i, j: t * P[i][j] + (1 - t) / n)
            assert inspect(mixed, pi, d)[1] == t * k + 1 - t


def comparisons():
    for n in range(2, 10):
        pi = [F(1, n)] * n
        # Jerison, Example 2.4. Use one-based indices in the formula.
        def jump(i, j):
            if i == n:
                return F(1, n)
            return F(1, i * (i + 1)) if j <= i else F(i, i + 1) * (j == i + 1)
        P = matrix(n, lambda i, j: jump(i + 1, j + 1))
        m = n // 2
        assert inspect(P, pi, n - 1)[2] <= F(1, m + 1)
        cycle = matrix(n, lambda i, j: (i + 1) % n == j)
        assert inspect(cycle, pi)[1] == F(n, m * (n - m))
    # Each row contains a forward move around a directed triangle.
    for options in product(range(4), repeat=3):
        counts = matrix(3, lambda i, j: (options[i] & 1)
                        if i == j else (1 if (j - i) % 3 == 1 else options[i] >> 1))
        inspect([[x / sum(row) for x in row] for row in counts])


if __name__ == "__main__":
    ages()
    clocks()
    comparisons()
    print("Exact cut, inverse trace, characteristic polynomial and power checks passed.")
