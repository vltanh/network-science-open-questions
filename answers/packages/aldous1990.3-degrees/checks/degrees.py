"""Independent finite checks for the root-degree comparison. Run without -O."""

from decimal import Decimal, localcontext
from itertools import combinations, permutations, product
from math import comb, prod
from random import Random


def trees(n):
    """Yield each labelled tree by decoding its Prüfer word."""
    for word in product(range(n), repeat=n - 2):
        degrees = [word.count(i) + 1 for i in range(n)]
        edges = []
        for v in word:
            u = degrees.index(1)
            edges.append(tuple(sorted((u, v))))
            degrees[u] -= 1
            degrees[v] -= 1
        edges.append(tuple(i for i in range(n) if degrees[i] == 1))
        yield edges


def weights(n, edges):
    w = [[0] * n for _ in range(n)]
    for (u, v), value in edges.items():
        w[u][v] = w[v][u] = value
    return w


def check_tails(w, counts, simple):
    """Compare integer cross-products. Root is 0 and counts use degree itself."""
    n = len(w)
    r = sum(w[0])
    assert r and counts[0] == 0 and sum(counts[r + 1:]) == 0
    a = r - 1
    total = sum(counts)
    assert total > 0
    if a == 0:
        assert counts[1] == total
        return
    budget = sum(sum(w[i]) - 1 for i in range(1, n) if w[i][0])
    tight = ordinary = actual = 0
    for k in range(r):
        actual += counts[k + 1]
        tight += comb(a, k) * a**k * budget**(a - k)
        assert actual * (a + budget)**a <= tight * total
        ordinary += comb(a, k) * r**(a - k)
        if budget <= a * r:
            gap = ordinary * total - actual * (r + 1)**a
            assert gap >= 0
            if simple and k < a:
                assert (gap == 0) == all(sum(row) == n - 1 for row in w)
    assert actual == total and tight == (a + budget)**a


def all_graphs(n):
    """The subset zeta transform sums the trees contained in each graph."""
    pairs = list(combinations(range(n), 2))
    bits = {e: 1 << i for i, e in enumerate(pairs)}
    rows = [[0] * n for _ in range(1 << len(pairs))]
    for tree in trees(n):
        mask = sum(bits[e] for e in tree)
        rows[mask][sum(0 in e for e in tree)] += 1
    for bit in bits.values():
        for mask, row in enumerate(rows):
            if mask & bit:
                for i, value in enumerate(rows[mask ^ bit]):
                    row[i] += value
    assert rows[-1] == [0] + [comb(n - 2, k) * (n - 1)**(n - 2 - k)
                             for k in range(n - 1)]
    for mask, row in enumerate(rows):
        if sum(row):
            w = weights(n, {e: 1 for e in pairs if bits[e] & mask})
            check_tails(w, row, True)


def parent_counts(w):
    """Follow parent pointers until the root is reached or a cycle appears."""
    n = len(w)
    counts = [0] * n
    choices = [[j for j, x in enumerate(row) if x] for row in w[1:]]
    for p in product(*choices):
        destinations = (0,) + p
        for i in range(1, n):
            v = i
            for _ in range(n - 1):
                v = destinations[v]
            if v:
                break
        else:
            counts[p.count(0)] += prod(w[i][j] for i, j in enumerate(p, 1))
    return counts


def determinant(w, z):
    interior = range(1, len(w))
    matrix = [[-w[i][j] for j in range(len(w))] for i in interior]
    for i in interior:
        matrix[i - 1][i] = sum(w[i][1:]) + z * w[i][0]
    result = 0
    for p in permutations(interior):
        inv = sum(x > y for x, y in combinations(p, 2))
        result += (-1)**inv * prod(row[j] for row, j in zip(matrix, p))
    return result


def weighted_examples():
    rng = Random(199003)
    for n in range(2, 8):
        pairs = list(combinations(range(n), 2))
        for case in range(10):
            if case == 0:
                w = weights(n, {e: int(0 in e) for e in pairs})
            elif case == 1:
                w = weights(n, {e: int(0 not in e) for e in pairs})
            elif case == 2:
                w = weights(n, {e: 1 for e in pairs})
            else:
                w = weights(n, {e: rng.randrange(2 if 0 in e else 4) for e in pairs})
            counts = parent_counts(w)
            independent = [0] * n
            for tree in trees(n):
                independent[sum(0 in e for e in tree)] += prod(w[i][j] for i, j in tree)
            assert independent == counts
            for z in range(-n, 2):
                assert determinant(w, z) == sum(c * z**i for i, c in enumerate(counts))
            if sum(counts):
                check_tails(w, counts, False)


def poisson():
    with localcontext() as ctx:
        ctx.prec = 65
        e_inv = Decimal(-1).exp()
        eps = Decimal("1e-60")
        for r in range(1, 121):
            p = (Decimal(r) / (r + 1))**(r - 1)
            ratio = (Decimal(2) / (r + 1)).exp()
            predicted = max(p - e_inv, (2 - Decimal(1) / r) * p - 2 * e_inv)
            total = reference = positive = maximum = Decimal(0)
            q = e_inv
            for k in range(r + 2):
                b = p * comb(r - 1, k) / r**k
                total += b
                reference += q
                positive += max(0, b - q)
                maximum = max(maximum, total - reference)
                assert reference - eps <= total <= ratio * reference + eps
                q /= k + 1
            assert abs(total - 1) < eps and abs(maximum - predicted) < eps
            assert abs(positive - predicted) < eps


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    for order in range(2, 7):
        all_graphs(order)
    weighted_examples()
    poisson()
    print("Root-degree comparisons, tree polynomials and Poisson checks passed.")
