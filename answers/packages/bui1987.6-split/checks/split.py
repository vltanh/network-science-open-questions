"""Exact small instances for the cut objective, enumeration and sibling margins."""
from collections import Counter, deque
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import factorial, isqrt, prod
from random import Random


def flow(n, nets, seed, scale):
    source = n + 2 * len(nets)
    sink = source + 1
    high = n + scale * len(nets) + 1
    cap = [Counter() for _ in range(sink + 1)]
    for i in range(n):
        if seed >> i & 1:
            cap[source][i] = 1
        else:
            cap[i][sink] = 1
    for j, net in enumerate(nets):
        a = n + 2 * j
        cap[a][a + 1] = scale
        for i in net:
            cap[i][a] = cap[a + 1][i] = high
    value = 0
    while True:
        queue = deque([source])
        parent = {source: source}
        while queue:
            i = queue.popleft()
            for j, c in cap[i].items():
                if c and j not in parent:
                    parent[j] = i
                    queue.append(j)
        if sink not in parent:
            return value
        j = sink
        while j != source:
            i = parent[j]
            cap[i][j] -= 1
            cap[j][i] += 1
            j = i
        value += 1


def cut_checks():
    rng = Random(386)
    for k in (3, 4, 5):
        n = 2*k
        pool = list(combinations(range(n), k))
        for trial in range(12):
            nets = rng.sample(pool, 1 + trial)
            masks = [sum(1 << i for i in net) for net in nets]
            boundary = [sum(0 < (x & m) < m for m in masks) for x in range(1 << n)]
            for j in range(1, k):
                seed = sum(1 << i for i in nets[0][:j])
                scale = 1 + trial % 3
                opt = min(scale * c + (seed ^ x).bit_count()
                          for x, c in enumerate(boundary))
                assert flow(n, nets, seed, scale) == opt
    print("Directed network optimum agrees with exhaustive split-net minimization.")


@cache
def pairings(sizes):
    """Total pairings by the quotas of the two children and the root."""
    if not sum(sizes):
        return Counter({(0, 0, 0): 1})
    i = next(j for j, t in enumerate(sizes) if t)
    left = list(sizes)
    left[i] -= 1
    out = Counter()
    for j, mult in enumerate(left):
        if mult:
            left[j] -= 1
            for limits, ways in pairings(tuple(left)).items():
                key = list(limits)
                if i != j:
                    key[i//2 if i//2 == j//2 else 2] += 1
                out[tuple(key)] += mult * ways
            left[j] += 1
    return out


def formula(d, a, b, z):
    def g(t):
        if t % 2 or t > d:
            return Fraction(0)
        return prod(Fraction(d-2*j, d) for j in range(t//2))

    total = Fraction(0)
    for edges in product([(0, 2), (0, 3), (1, 2), (1, 3)], repeat=z):
        t = [a, a, b, b]
        for i, j in edges:
            t[i] += 1
            t[j] += 1
        assert sum(prod((-1)**(x * y) for x, y in zip(sign, t))
                   for sign in product(range(2), repeat=4)) == 16 * all(x % 2 == 0 for x in t)
        total += prod(g(x) for x in t)
    base = prod(range(1, d, 2))**4
    return total * base * d**(a+b+z) / (factorial(a)*factorial(b)*factorial(z))


def count_checks():
    for d in (2, 4, 6):
        direct = pairings((d,)*4)
        assert sum(direct.values()) == prod(range(1, 4*d, 2))
        for quotas in product(range(4), repeat=3):
            assert direct[quotas] == formula(d, *quotas)
    print("Slot formula and parity filter agree with direct pairing counts.")


def margin_checks():
    for height in range(2, 5):
        leaves = 2**height
        size = leaves**6
        w = [2*(isqrt(size*2**j)//2) for j in range(height + 1)]
        u = [0] + [Fraction(w[j], 4**(j-1)) for j in range(1, height + 1)]
        for j in range(2, height + 1):
            assert 101*u[j] < 99*u[j-1]
            child = set(range(2**(j-1)))
            other = set(range(2**j)) - child
            for k in range(1, 3*len(child)//5+1):
                for subset in combinations(child, k):
                    inside = sum(u[(i ^ l).bit_length()] for i in subset
                                 for l in child.difference(subset))
                    out = sum(u[(i ^ l).bit_length()] for i in subset for l in other)
                    assert 99*inside > 101*out
    print("Pair thresholds and whole-leaf cut margins hold at the tested heights.")


if __name__ == "__main__":
    cut_checks()
    count_checks()
    margin_checks()
