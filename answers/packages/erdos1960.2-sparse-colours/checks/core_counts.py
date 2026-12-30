"""Exact enumeration for the low-density expansion and the conditional core."""

from fractions import Fraction
from itertools import combinations
from math import comb, factorial, perm

from finite_extensions import minimum_cost


def partitions(vertices, b):
    """Use the least unused label to identify the next block."""
    if not vertices:
        yield ()
        return
    first, *tail = vertices
    for rest in combinations(tail, b - 1):
        remaining = tuple(v for v in tail if v not in rest)
        for blocks in partitions(remaining, b):
            yield ((first,) + rest,) + blocks


def leading(q, u):
    b = q + 1
    k, t = b * u, u * comb(b, 2)
    edge_sets = [frozenset(e for block in p for e in combinations(block, 2))
                 for p in partitions(tuple(range(k)), b)]
    count = len(edge_sets)
    assert all(len(edges) == t for edges in edge_sets)
    assert count == len(set(edge_sets))
    assert count * factorial(b)**u * factorial(u) == factorial(k)
    words = count * 2**t * factorial(t)
    factor = Fraction(words, factorial(k) * factorial(t))
    assert factor == Fraction(2**t, factorial(b)**u * factorial(u))
    if (q, u) == (3, 1):
        assert factor == Fraction(8, 3)
    print(f"q={q}, u={u}: coefficient of d^{t} is {factor}.")
    return words


def enumerate_cores(n, q):
    edges = tuple(combinations(range(n), 2))
    size = len(edges)
    cost = minimum_cost(n, edges, q)
    stars = [sum(1 << i for i, e in enumerate(edges) if v in e) for v in range(n)]
    b = q + 1
    h = comb(b, 2)
    cliques = {sum(1 << i for i, (v, w) in enumerate(edges) if v in S and w in S)
               for S in combinations(range(n), b)}
    totals = [0] * (size + 1)
    for graph in range(1 << size):
        core = graph
        while True:
            small = next((s for s in stars if 0 < (s & core).bit_count() < q), None)
            if small is None:
                break
            core &= ~small
        assert cost(graph) == cost(core)
        excess = core.bit_count() - sum(bool(s & core) for s in stars)
        for u in range(1, cost(graph) + 1):
            if q == 3 or u == 1:
                assert excess >= u * (h - b)
                if excess == u * (h - b):
                    # Two disjoint cliques would need more than n labels.
                    assert u == 1 and core in cliques
        totals[graph.bit_count()] += sum((graph & c) == c for c in cliques)
    words = leading(q, 1)
    for m, total in enumerate(totals):
        if m < h:
            assert total == 0
        else:
            assert total == comb(n, b) * comb(size - h, m - h)
        expectation = Fraction(comb(m, h) * comb(n, b) * words, 2**h * perm(size, h))
        assert Fraction(total, comb(size, m)) == expectation
    print(f"Core and witness identities hold for all graphs on {n} labels with q={q}.")


if __name__ == "__main__":
    enumerate_cores(6, 3)
    enumerate_cores(6, 4)
    leading(3, 2)
    leading(3, 3)
    leading(5, 1)
