"""Exact leaf transport and crossing laws in the uniform simple graph process."""

from fractions import Fraction
from itertools import combinations, product
from math import comb


def edge_mask(edges, predicate):
    return sum(1 << i for i, (u, v) in enumerate(edges) if predicate(u, v))


def verify(n, q):
    edges = list(combinations(range(n), 2))
    size = len(edges)
    stars = [edge_mask(edges, lambda u, v: w in (u, v)) for w in range(n)]
    conflicts = {
        edge_mask(edges, lambda u, v: colours[u] == colours[v])
        for colours in product(range(q), repeat=n)
    }
    graphs = range(1 << size)
    costs = [min((x & mask).bit_count() for mask in conflicts) for x in graphs]
    tests = []
    for x in graphs:
        common = (1 << size) - 1
        for mask in conflicts:
            if (x & mask).bit_count() == costs[x]:
                common &= mask
        fatal = (common & ~x).bit_count()
        assert fatal == sum(costs[x | (1 << e)] > costs[x] for e in range(size))
        tests.append(fatal)

    for budget in range(costs[-1]):
        mass = [0] * (size + 1)
        starts = [0] * (size + 1)
        ends = [0] * (size + 1)
        bad = [0] * (size + 1)
        for x in graphs:
            m = x.bit_count()
            bad[m] += int(costs[x] > budget)
            if costs[x] == budget:
                mass[m] += tests[x]
                for star in stars:
                    degree = (star & x).bit_count()
                    if degree == 0:
                        starts[m] += (n - 1) * tests[x]
                        for i in range(size):
                            bit = 1 << i
                            if bit & star:
                                assert costs[x | bit] == costs[x]
                                assert tests[x | bit] == tests[x]
                    elif degree == 1:
                        ends[m] += tests[x]
        assert starts[:-1] == ends[1:]
        cdf = [Fraction(a, comb(size, m)) for m, a in enumerate(bad)]
        probs = []
        for m in range(size):
            delta = Fraction(mass[m], comb(size, m) * (size - m))
            assert delta == cdf[m + 1] - cdf[m]
            probs.append(delta)
        assert sum(probs) == 1
        mean = sum(Fraction(1) - p for p in cdf)
        assert mean == sum((m + 1) * p for m, p in enumerate(probs))
        print(f"n={n}, q={q}, budget={budget}, mean crossing={mean}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    verify(6, 3)
    verify(6, 4)
