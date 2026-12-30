"""Finite tests for the leaf shift, the split into parts and the surplus witnesses."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb


def minimum_cost(n, edges, q):
    masks = {
        sum(1 << i for i, (u, v) in enumerate(edges) if x[u] == x[v])
        for x in product(range(q), repeat=n)
    }

    @cache
    def cost(graph):
        return min((graph & mask).bit_count() for mask in masks)

    return cost


def path():
    # The first positions run through a subgraph of K6. The reserve contains
    # the other edges of K6 and leaves rooted at vertices 6 and 7.
    n = 8
    edges = tuple(combinations(range(6), 2)) + ((6, 0), (7, 1))
    costs = [minimum_cost(n, edges, q) for q in (3, 4)]
    b = 2
    length = 12
    t = len(edges) - length
    observed = range(t, length + 1)
    marked = tuple(range(15, 17))

    def signature(word):
        x = sum(1 << i for i in word)
        return tuple(cost(x) for cost in costs)

    # Condition on the word and the coins at unmarked positions.
    for rotation in range(15):
        order = tuple((j + rotation) % 15 for j in range(15))
        front, unmarked = order[:length], order[length:]
        for bits in product((0, 1), repeat=t - b):
            tails = tuple(i for i, bit in zip(unmarked, bits) if not bit)
            y = tuple(signature(tails + front[:i + sum(bits)]) for i in range(length + 1))
            actual = Counter()
            predicted = Counter()
            for extra in product((0, 1), repeat=b):
                first = tails + tuple(i for i, bit in zip(marked, extra) if not bit)
                values = tuple(signature((first + front)[:m]) for m in observed)
                assert values == tuple(y[m - t + sum(extra)] for m in observed)
                actual[values] += 1
            for j in range(b + 1):
                predicted[tuple(y[m - t + j] for m in observed)] += comb(b, j)
            assert actual == predicted
    print("Translated joint cost paths agree for all reserve coins.")


def witnesses(n, q):
    edges = tuple(combinations(range(n), 2))
    cost = minimum_cost(n, edges, q)
    subsets = range(1 << n)
    full = subsets[-1]
    inside = [sum(1 << i for i, (u, v) in enumerate(edges)
                  if s >> u & 1 and s >> v & 1) for s in subsets]
    stars = [inside[full] ^ inside[full ^ (1 << u)] for u in range(n)]
    cross = [1 << i for i, (u, v) in enumerate(edges) if u < n // 2 <= v]
    left = (1 << (n // 2)) - 1
    right = full ^ left

    for x in range(1 << len(edges)):
        degree = [(x & star).bit_count() for star in stars]
        high = sum(1 << u for u, d in enumerate(degree) if d >= q)
        retained = (x & inside[high] & sum(cross)).bit_count()
        excess = cost(x) - cost(x & inside[left]) - cost(x & inside[right])
        assert 0 <= q * excess <= retained

        if not cost(x):
            continue
        # Maximise total cost over collections of disjoint witnesses.
        best = {0: 0}
        for s in subsets[1:]:
            sub = x & inside[s]
            v = cost(sub)
            if not v or s.bit_count() + q * v > sub.bit_count() + (q == 3):
                continue
            for used, old in tuple(best.items()):
                if not (s & used):
                    best[s | used] = max(best.get(s | used, 0), old + v)
        assert max(best.values()) == cost(x)
    print(f"Split and disjoint witness bounds passed for n={n}, q={q}.")


if __name__ == "__main__":
    path()
    witnesses(6, 3)
    witnesses(6, 4)
