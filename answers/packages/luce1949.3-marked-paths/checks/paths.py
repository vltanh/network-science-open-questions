"""Compare direct walk enumeration, signed clusters and the marked recurrence."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb, factorial, perm
from random import Random


class Polynomial:
    """A finite integral sum of words. Multiplication concatenates their letters."""

    def __init__(self, coeff):
        self.coeff = {w: n for w, n in coeff.items() if n}

    @staticmethod
    def lift(other):
        return other if isinstance(other, Polynomial) else Polynomial({"": other})

    def __eq__(self, other):
        return self.coeff == self.lift(other).coeff

    def __add__(self, other):
        result = Counter(self.coeff)
        result.update(self.lift(other).coeff)
        return Polynomial(result)

    __radd__ = __add__

    def __neg__(self):
        return Polynomial({w: -n for w, n in self.coeff.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return self.lift(other) - self

    def __mul__(self, other):
        result = Counter()
        for u, a in self.coeff.items():
            for v, b in self.lift(other).coeff.items():
                result[u + v] += a * b
        return Polynomial(result)

    def __rmul__(self, other):
        return self.lift(other) * self


def square(d, entry):
    return [[entry(i, j) for j in range(d)] for i in range(d)]


def matmul(a, b):
    return square(len(a), lambda i, j: sum(a[i][k] * b[k][j] for k in range(len(a))))


def cluster_weight(word):
    """Inclusion and exclusion on occurrences of rooted simple cycles.

    A chosen set of occurrences is a cluster exactly when it crosses every
    internal cut between letters. Each letter here denotes an arc.
    """
    n = len(word) - 1
    if n < 2 or any(a == b for a, b in zip(word, word[1:])):
        return 0
    occurrences = []
    for l, r in combinations(range(n + 1), 2):
        if word[l] == word[r] and len(set(word[l:r])) == r - l:
            occurrences.append(set(range(l + 1, r)))
    total = 0
    for k in range(1, len(occurrences) + 1):
        for subset in combinations(occurrences, k):
            if len(set().union(*subset)) == n - 1:
                total += (-1) ** k
    return total


def two_pairs(word):
    """Read the equal pairs of positions specified in section 5.09."""
    last = len(word) - 1
    pairs = [(l, r) for l, r in combinations(range(last + 1), 2) if word[l] == word[r]]
    return (
        len(pairs) == 2
        and any(l == 0 and r < last for l, r in pairs)
        and any(l > 0 and r == last for l, r in pairs)
    )


def enumerate_walks(x, limit):
    vertices = range(len(x))
    def family():
        return [square(len(x), lambda i, j: 0) for _ in range(limit + 1)]
    red, simple, double, clusters = (family() for _ in range(4))

    def visit(word, weight):
        n, i, j = len(word) - 1, word[0], word[-1]
        table = simple if len(set(word)) == len(word) else red
        table[n][i][j] += weight
        if two_pairs(word):
            double[n][i][j] += weight
        sign = cluster_weight(word)
        if sign:
            clusters[n][i][j] += sign * weight
        if n < limit:
            for k in vertices:
                if x[j][k] != 0:
                    visit(word + (k,), weight * x[j][k])

    for i in vertices:
        visit((i,), 1)
    return red, simple, double, clusters


def marked(x, n, powers, history, cut=None):
    """Read histories at empty masks and memoize normalized nonempty masks."""
    vertices = range(len(x))

    def read(t, mask, i, j):
        return cell(t, mask & ~(1 << i) & ~(1 << j), i, j)

    @cache
    def cell(t, mask, i, j):
        k = mask.bit_count()
        assert k + t <= n
        if k == 0:
            return powers[t][i][j] - history[t][i][j]
        if i == j or k >= t or cut == (t, k):
            return 0
        assert k <= (n - 1) // 2
        return sum(
            x[i][u] * (read(t - 1, mask, u, j) - read(t - 1, mask | (1 << i), u, j))
            for u in vertices if x[i][u] != 0
        )

    def first(i, j):
        return sum(
            x[i][u] * (history[n - 1][u][j] + read(n - 1, 1 << i, u, j))
            for u in vertices if x[i][u] != 0
        )

    def correction(i, j):
        if i == j or n < 2:
            return 0
        return sum(
            x[i][u] * read(n - 2, (1 << i) | (1 << j), u, v) * x[v][j]
            for u, v in product(vertices, repeat=2) if x[i][u] != 0 and x[v][j] != 0
        )

    red, double = square(len(x), first), square(len(x), correction)
    cell.cache_clear()
    return red, double


def check(x, limit):
    r, p, d, c = enumerate_walks(x, limit)
    m = len(x)
    powers = [square(m, lambda i, j: int(i == j))]
    history = [square(m, lambda i, j: 0)]
    for n in range(1, limit + 1):
        powers.append(matmul(x, powers[-1]))
        assert square(m, lambda i, j: r[n][i][j] + p[n][i][j]) == powers[n]
        y, z = marked(x, n, powers, history)
        assert y == r[n] and z == d[n], (x, n)
        history.append(y)
        leading = matmul(x, r[n - 1])
        terms = [matmul(c[k], p[n - k]) for k in range(2, n + 1)]
        # The cycle patterns use the loop-free matrix. A loop in the first
        # position followed by a simple tail contributes separately.
        assert square(m, lambda i, j:
                      leading[i][j] + x[i][i] * p[n - 1][i][j]
                      - sum(term[i][j] for term in terms)) == r[n]
        if n >= 2:
            trailing = matmul(r[n - 1], x)
            middle = matmul(matmul(x, r[n - 2]), x)
            assert square(m, lambda i, j: powers[n][i][i] if i == j else
                          leading[i][j] + trailing[i][j] - middle[i][j] - z[i][j]) == r[n]


def check_complete(m):
    x = square(m, lambda i, j: int(i != j))
    powers = [square(m, lambda i, j: int(i == j))]
    history = [square(m, lambda i, j: 0)]
    for n in range(1, m + 1):
        powers.append(matmul(x, powers[-1]))
        y, _ = marked(x, n, powers, history)
        assert y == square(m, lambda i, j: powers[n][i][j]
                           - (0 if i == j else perm(m - 2, n - 1)))
        if n < m:
            for r in range(1, (n - 1) // 2 + 1):
                t = n - r
                pruned, _ = marked(x, n, powers, history, cut=(t, r))
                signed = ((-1) ** (r - 1) * perm(m - 2, r)
                          * factorial(t - 1) * comb(m - 2 - r, t - 1 - r))
                assert signed != 0
                assert square(m, lambda i, j: y[i][j] - pruned[i][j]) == square(
                    m, lambda i, j: 0 if i == j else signed
                )
        history.append(y)


def main():
    if not __debug__:
        raise RuntimeError("The checks require active assertions.")
    assert not two_pairs((0, 1, 0, 2, 0))
    assert two_pairs((0, 1, 0, 1))
    assert cluster_weight((0, 1, 0, 1)) == 1
    for m in range(1, 4):
        for mask in range(1 << (m * m)):
            check(square(m, lambda i, j: mask >> (i * m + j) & 1), 5)
    for mask in range(1 << 12):
        def entry(i, j):
            return 0 if i == j else mask >> (3 * i + j - int(j > i)) & 1
        check(square(4, entry), 5)
    rng = Random(1949)
    for m in range(3, 7):
        check(square(m, lambda i, j: rng.choice([0, 0, -2, -1, 0, 2])), 6)
    check(square(3, lambda i, j: Polynomial({chr(97 + 3 * i + j): 1})), 5)
    star = [[0, 1, 1], [1, 0, 0], [1, 0, 0]]
    r, p, d, _ = enumerate_walks(star, 4)
    lead = matmul(star, r[3])[0][0]
    trail = matmul(r[3], star)[0][0]
    inner = matmul(matmul(star, r[2]), star)[0][0]
    assert (lead, trail, inner, d[4][0][0]) == (4, 4, 2, 0)
    assert (p[4][0][0], r[4][0][0]) == (0, 4)
    check_complete(6)
    check_complete(9)
    print("Walks, signed clusters, marked tables and the sharp loss formula agree.")


if __name__ == "__main__":
    main()
