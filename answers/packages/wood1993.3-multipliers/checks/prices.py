"""Exact reference solvers and small exhaustive tests for the multiplier bounds."""

from fractions import Fraction as F
from itertools import accumulate, combinations, combinations_with_replacement, product
from math import ceil


def path_price(costs, budget):
    """Return the reciprocal next cost (zero if all fit) and survivor count."""
    a = sorted(costs)
    for i, total in enumerate(accumulate(a)):
        if total > budget:
            return F(1, a[i]), len(a) - i
    return F(0), 0


def score(costs, budget, x):
    return sum(min(1, x*r) for r in costs) - x*budget


def lines(costs, budget):
    """For each number deleted, only the cheapest deletion can matter."""
    a = sorted(costs)
    return [(len(a)-i, t-budget) for i, t in enumerate(accumulate(a, initial=0))]


def support_price(cuts, budget):
    """Optimize over breakpoints of the lower envelope on a supplied cut family."""
    branches = sorted({line for c in cuts for line in lines(c, budget)})
    candidates = {F(0), F(1)}
    for (b, s), (d, t) in combinations(branches, 2):
        if s != t:
            x = F(b-d, t-s)
            if 0 < x < 1:
                candidates.add(x)
    value, x = max((min(b+s*y for b, s in branches), y) for y in candidates)
    assert value == min(score(c, budget, x) for c in cuts)
    return x, value


def surviving(costs, budget):
    """Enumerate the affordable deletions, indexing ties separately."""
    return min(len(costs)-sum(bits) for bits in product([0, 1], repeat=len(costs))
               if sum(b*c for b, c in zip(bits, costs)) <= budget)


def check_support(cuts, budget):
    k = min(path_price(c, budget)[1] for c in cuts)
    u = min(map(len, cuts)) - k
    assert 0 <= u <= budget
    x, value = support_price(cuts, budget)
    assert 0 <= ceil(value) <= k
    if k:
        y = F(k, k + budget - u)
        assert k*y <= min(score(c, budget, y) for c in cuts) <= value
    else:
        assert value == 0
    return k, u, x, value


def zigzag(k, r, u):
    """Return maximum paths as labeled arc lists, using distinct parallel arcs."""
    last = r-u
    xs = ["s"] + [f"x{j}" for j in range(1, last+1)]
    ys = [f"y{j}" for j in range(last+1)]
    paths = []

    def path(vertices, costs):
        assert len(set(vertices)) == len(vertices) == len(costs) + 1
        paths.append([(len(paths), i, v, w, c)
                      for i, (v, w, c) in enumerate(zip(vertices, vertices[1:], costs))])

    for _ in range(k):
        path(xs + ys + ["t"], [r]*last + [1] + [r]*(last+1))
    path([v for pair in zip(xs, ys) for v in pair] + ["t"], [1, r]*(last+1))
    for _ in range(u-1):
        path(["s", "t"], [1])
    return paths


def enumerate_cuts(paths):
    arcs = [e for p in paths for e in p]
    assert len(set(arcs)) == len(arcs)
    assert sum(v == "s" for _, _, v, _, _ in arcs) == len(paths)
    vertices = sorted({v for _, _, v, _, _ in arcs} - {"s", "t"})
    cuts = set()
    for selected in product([0, 1], repeat=len(vertices)):
        shore = {"s"} | {v for v, bit in zip(vertices, selected) if bit}
        cuts.add(tuple(sorted(c for _, _, v, w, c in arcs if v in shore and w not in shore)))
    return cuts


def test_prices():
    small = [a for n in range(4) for a in combinations_with_replacement(range(1, 5), n)]
    for r in range(7):
        for c in small:
            x, count = path_price(c, r)
            assert count == surviving(c, r) == ceil(score(c, r, x))
            assert score(c, r, x) == support_price([c], r)[1]
            if c:
                d = min(c)
                uniform = max(F(), len(c)-F(r, d))
                assert uniform <= score(c, r, x)
        for a, b in combinations_with_replacement(small, 2):
            check_support((a, b), r)
    for r in range(2, 15):
        x, k = path_price([1, r], r)
        assert x == F(1, r) and k == 1 and score([1, r], r, x) == F(1, r)
    print("Prefix, ties, affordability, zero budget and cut comparisons pass.")


def test_sharp():
    for r in range(1, 6):
        for k in range(1, 5):
            cuts = [(1,)*(r+k), (r+1,)*k]
            a, b, _, z = check_support(cuts, r)
            assert (a, b, z) == (k, 0, F(k*k, k+r))
            for u in range(1, r+1):
                paths = zigzag(k, r, u)
                a, b, _, z = check_support(enumerate_cuts(paths), r)
                assert (a, b, z) == (k, u, F(k*k, k+r-u))
                costs = [min(e[-1] for e in path) for path in paths]
                assert path_price(costs, r)[1] == max(0, k+u-r)
    # Only the extremal cuts are needed for this large instance.
    k, r, u = 9, 20, 1
    cuts = [(1,)*(r+k), (1,)*u + (r,)*k]
    x, z = support_price(cuts, r)
    assert x == F(9, 28) and z == F(81, 28)
    reciprocal = max(ceil(min(score(c, r, F(1, d)) for c in cuts)) for d in (1, r))
    assert reciprocal == 1 < ceil(z) == 3
    print(f"Sharp cut families pass. Price {x} gives {ceil(z)}, reciprocal prices at most {reciprocal}.")


if __name__ == "__main__":
    test_prices()
    test_sharp()
