"""Compare weighted pairing moments with direct enumeration, using exact arithmetic."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb, prod


def pairings(points):
    if not points:
        yield ()
        return
    for i in range(1, len(points)):
        for pairs in pairings(points[1:i] + points[i + 1:]):
            yield ((points[0], points[i]),) + pairs


def matches(size):
    assert size >= 0 and size % 2 == 0
    return prod(range(1, size, 2))


def components(n, edges):
    """Isolated vertices are included. Wire multiplicities are kept."""
    groups = [{i} for i in range(n)]
    for x, y in edges:
        if groups[x] is not groups[y]:
            union = groups[x] | groups[y]
            for v in union:
                groups[v] = union
    return [group for v, group in enumerate(groups) if v == min(group)]


def weight(sizes, u, v):
    return prod(v if s % 2 else u for s in sizes)


def direct(n, d):
    """Sum over factors of each pairing before squaring its weight."""
    for pairs in pairings(tuple(range(n * d))):
        graph = [(i // d, j // d) for i, j in pairs]
        factors = Counter()
        for chosen in combinations(graph, n):
            degrees = [0] * n
            for i, j in chosen:
                degrees[i] += 1
                degrees[j] += 1
            if min(degrees) == 2:
                sizes = [len(g) for g in components(n, chosen)]
                odd = sum(i % 2 for i in sizes)
                factors[len(sizes) - odd, odd] += 1
        yield factors


@cache
def B(s, u, v):
    if s == 0:
        return Fraction(1)
    # Choose the cycle containing vertex zero and pair the rest.
    total = 0
    for j in range(1, s + 1):
        choices = prod(range(s - j + 1, s)) * 2 ** (j - 1)
        total += choices * (v if j % 2 else u) * matches(2 * (s - j)) * B(s - j, u, v)
    return total / matches(2 * s)


def close(h, t, u, v):
    value = B(t, u, v)
    for i in range(t, h):
        value *= (2 * i + u) / (2 * i + 1)
    return value


def closure_check(h, u, v):
    sums = [0] * (h + 1)
    for pairs in pairings(tuple(range(2 * h))):
        groups = components(h, [(x // 2, y // 2) for x, y in pairs])
        for t in range(h + 1):
            orders = [sum(1 if i < t else 2 for i in g) for g in groups]
            sums[t] += weight(orders, u, v)
    for t, total in enumerate(sums):
        assert total == matches(2 * h) * close(h, t, u, v)


def second(n, d, u, v):
    """Assign overlap types and enumerate only the shared pairs."""
    total = 0
    for k in range(n // 2 + 1):
        for b in range(n - 2 * k + 1):
            c = n - 2 * k - b
            ways = comb(n, 2 * k) * comb(n - 2 * k, b) * comb(d, 2) ** n
            ways *= (2 * (d - 2)) ** (2 * k) * comb(d - 2, 2) ** c
            if not ways:
                continue
            h = k + c
            ways *= matches((d - 4) * n + 2 * k + 2 * b) * matches(2 * h) ** 2
            owner = list(range(2 * k)) + [2 * k + i // 2 for i in range(2 * b)]
            for pairs in pairings(tuple(range(len(owner)))):
                groups = components(2 * k + b, [(owner[i], owner[j]) for i, j in pairs])
                cycles = [len(g) for g in groups if min(g) >= 2 * k]
                paths = [len(g) for g in groups if min(g) < 2 * k]
                assert len(paths) == k
                t = c + sum(s % 2 for s in paths)
                total += ways * (weight(cycles, u, v) * close(h, t, u, v)) ** 2
    return total


def main():
    weights = [(1, 0), (2, 0), (0, 1), (1, 1), (2, 3),
               (Fraction(1, 2), Fraction(3, 2))]
    weights = [(Fraction(u), Fraction(v)) for u, v in weights]
    for u, v in weights:
        for h in range(6):
            closure_check(h, u, v)
    for n, d in [(4, 3), (3, 4), (2, 4), (2, 5), (2, 6)]:
        counts = Counter(tuple(sorted(f.items())) for f in direct(n, d))
        assert sum(counts.values()) == matches(n * d)
        for u, v in weights:
            moment = square = 0
            for polynomial, multiplicity in counts.items():
                y = sum(m * u ** even * v ** odd for (even, odd), m in polynomial)
                moment += multiplicity * y
                square += multiplicity * y ** 2
            assert moment == comb(d, 2) ** n * matches(2 * n) * matches(n * (d - 2)) * B(n, u, v)
            assert square == second(n, d, u, v)
        print(f"n={n} d={d} weighted pairing moments agree")


if __name__ == "__main__":
    main()
