"""Finite tests of the renewal law, strip barriers and cluster-volume estimates."""
from collections import Counter
from fractions import Fraction as F
from itertools import product


def stationary_axis():
    law = {1: F(5, 8), 2: F(1, 4), 4: F(1, 8)}
    mean = sum(k * p for k, p in law.items())
    pi = {(k, j): p / (2*mean) for k, p in law.items() for j in range(2*k)}
    pushed = Counter()
    for (k, j), p in pi.items():
        if j+1 < 2*k:
            pushed[k, j+1] += p
        else:
            for length, q in law.items():
                pushed[length, 0] += p*q
    assert pi == pushed and sum(pi.values()) == 1
    assert sum(p for (k, j), p in pi.items() if j < k) == F(1, 2)
    for h in range(3):
        prob = sum(p for (k, j), p in pi.items() if h <= j < k-h)
        expected = sum(max(k-2*h, 0) * p for k, p in law.items()) / (2*mean)
        assert prob == expected
    dist = Counter()
    for (k, j), prob in pi.items():
        dist[2*k] += prob
    for n in range(1, 70):
        tail = sum(p*q for x, p in dist.items() for y, q in dist.items() if x*y >= n)
        assert n * tail <= sum(x*p for x, p in dist.items()) ** 2


def groups():
    h, m = 3, 3
    for lengths in product(range(1, 5), repeat=6):
        if any(max(lengths[i:i+m]) < h for i in range(len(lengths)-m+1)):
            continue
        for lo in range(0, 2*sum(lengths), 3):
            for hi in range(lo+1, 2*sum(lengths)+1, 5):
                wall = offset = 0
                for width in lengths:
                    if lo <= offset and offset + 2*width <= hi and width >= h:
                        wall += width
                    offset += 2*width
                assert hi-lo <= 4*max(lengths) + 2*h*m + (2+2*h*m)*wall


def grid():
    # A test depends on adjacent bits. Tests of the same parity use disjoint bits.
    n = 8
    law = Counter()
    for bits in product((0, 1), repeat=n):
        tests = sum(bits[i]*bits[(i+1) % n] for i in range(n))
        law[tests] += F(7**(n-sum(bits)), 8**n)
    assert sum(law.values()) == 1
    for k in range(n//2+1):
        assert sum(p for j, p in law.items() if j >= 2*k) <= F(n, 64)**k


def rectangles():
    # Horizontal and vertical edges on a four by three vertex rectangle.
    edges = [(a, a+1) for a in range(12) if a % 4 < 3]
    edges += [(a, a+4) for a in range(8)]
    n = len(edges)
    left, right = {0, 4, 8}, {3, 7, 11}
    wall = {1, 2}
    # The good columns lie at the ends. Weak bonds touch the middle strip.
    weak = sum(1 << i for i, (a, b) in enumerate(edges)
               if a % 4 in wall or b % 4 in wall)
    crossing = sum(1 << i for i, (a, b) in enumerate(edges)
                   if a % 4 == 1 and b == a+1)
    backbone = sum(1 << i for i, (a, b) in enumerate(edges)
                   if a % 4 == b % 4 == 0)
    mixed = Counter()
    good, forced = Counter(), Counter()
    for mask in range(1 << n):
        comp = list(range(12))
        for i, (a, b) in enumerate(edges):
            if mask & (1 << i) and comp[a] != comp[b]:
                x, y = comp[a], comp[b]
                comp = [y if j == x else j for j in comp]
        roots = {comp[i] for i in left}
        weight = 3**(mask ^ weak).bit_count()
        if any(comp[i] in roots for i in right):
            assert mask & crossing
            mixed["span"] += weight
        if mask & crossing:
            mixed["strip"] += weight
        mixed["all"] += weight
        volume = comp.count(comp[0])
        homogeneous = 3**mask.bit_count()
        good[volume] += homogeneous
        if mask & backbone == backbone:
            forced[volume] += homogeneous
    assert mixed["all"] == 4**n
    assert mixed["span"] <= mixed["strip"]
    assert F(mixed["strip"], mixed["all"]) == 1-F(3, 4)**3
    assert F(sum(forced.values()), sum(good.values())) == F(3, 4)**2
    for k in range(1, 13):
        def tail(hist):
            return F(sum(v for i, v in hist.items() if i >= k), sum(hist.values()))
        assert tail(forced) >= tail(good)
    a = F(sum(i*v for i, v in forced.items()), 24*sum(forced.values()))
    assert F(sum(v for i, v in forced.items() if i >= 12*a), sum(forced.values())) >= a


if __name__ == "__main__":
    stationary_axis()
    groups()
    grid()
    rectangles()
    print("Finite renewal, wall, cell and bond checks passed.")
