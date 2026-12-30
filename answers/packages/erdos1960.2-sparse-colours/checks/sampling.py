"""Exact enumeration of simple prefixes followed by independent draws."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial, prod


def verify(n, q, horizon):
    edges = tuple(combinations(range(n), 2))
    N = len(edges)
    violations = {
        tuple(i for i, (u, v) in enumerate(edges) if x[u] == x[v])
        for x in product(range(q), repeat=n)
    }

    def optimum(c):
        return min(sum(c[i] for i in mask) for mask in violations)

    # Tally every ordered word by its multiset of final edges. Prefix order
    # cancels since each prescribed support has the same number of orders.
    counts = {(k, m - k): Counter() for m in range(horizon + 1)
              for k in range(min(N, m) + 1)}
    repeated = Counter()
    for m in range(horizon + 1):
        for word in combinations_with_replacement(range(N), m):
            c = Counter(word)
            cost = optimum(c)
            fatal = set()
            for e in c:
                c[e] += 1
                if optimum(c) > cost:
                    fatal.add(e)
                c[e] -= 1
            assert len(fatal) <= cost
            denominator = prod(factorial(x) for x in c.values())
            for k in range(len(c) + 1):
                for prefix in combinations(c, k):
                    # One copy of each prefix edge is absent from the suffix.
                    ways = factorial(m - k) * prod(c[i] for i in prefix) // denominator
                    counts[k, m - k][cost] += ways
                    repeated[k, m - k, cost] += ways * len(fatal.intersection(prefix))

    for (k, d), tally in counts.items():
        assert sum(tally.values()) == comb(N, k) * N**d
    if (n, q) == (4, 3):
        # Five edges of K4 occur twice and a single edge occurs once.
        # Repeating that edge forces a second monochromatic occurrence.
        assert repeated[5, 6, 1] > 0

    def survival(k, d, budget):
        return Fraction(sum(v for i, v in counts[k, d].items() if i <= budget), comb(N, k) * N**d)

    for r in range(3):
        def S(k, d):
            return survival(k, d, r)

        def B(k, d):
            return Fraction(repeated[k, d, r], comb(N, k) * N**d)

        def T(m):
            return sum(k * S(k, m - k) for k in range(1, m + 1))

        for j in range(horizon):
            for k in range(min(j + 1, N)):
                d = j - k
                assert N * (S(k, d + 1) - S(k + 1, d)) == k * (S(k, d) - S(k + 1, d)) - B(k, d)
            if j >= N:
                continue
            m = j + 1
            loss = sum(B(k, j - k) for k in range(m))
            error = S(0, m) - S(m, 0)
            assert N * error == T(j) - T(m) + sum(S(k, m - k) for k in range(1, m + 1)) - loss
            if r == 0:
                assert error >= 0 and loss == 0
                assert N * error == sum(k * (S(k, j - k) - S(k + 1, j - k))
                                        for k in range(m))

        for j in range(1, horizon + 1):
            prob = Fraction(counts[0, j][r], N**j)
            assert r * prob <= j * (survival(0, j - 1, r - 1) - survival(0, j, r - 1))
    print(f"Sampling identities passed for n={n}, q={q} through length {horizon}.")


if __name__ == "__main__":
    verify(4, 3, 12)
    verify(5, 3, 8)
