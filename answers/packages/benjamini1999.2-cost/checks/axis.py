"""Packing, edge charges and periodic laws on the free group of rank two."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd


A = (0, 1, 3)


def subsets(points):
    for n in range(len(points) + 1):
        yield from combinations(points, n)


def occupancy(points, offsets=A):
    return Counter(x - i for x in points for i in offsets)


def check_prices():
    price = (0, 0, 1, 26)
    extra = (0, 37, 87, 119)
    for s, r in product(range(4), repeat=2):
        assert 19*s*r <= price[r] + price[s] + extra[s]
    for points in subsets(range(12)):
        if not points:
            continue
        slots = occupancy(points)
        bill = 2 * sum(price[r] for r in slots.values())
        bill += max(extra[r] for r in slots.values())
        # Maximize the number of possible witnesses with spacing at least four.
        witnesses = []
        for x in points:
            if {x-2, x-1, x+1} & set(points):
                continue
            if not witnesses or witnesses[-1] + 4 <= x:
                witnesses.append(x)
        special = len(points) == 3 and 3 in slots.values()
        assert bill + 15 * len(witnesses) <= 52 * len(points) + 15 * special


def check_histories():
    # State bit i records a start i+1 positions before the current index.
    for tail in subsets(range(1, 7)):
        tile = (0, *tail)
        if gcd(*tile) != 1:
            continue
        k, m = len(tile), max(tile)
        mask = (1 << m)-1
        cycles = []
        for start in range(1 << m):
            state = start
            seen = {}
            bits = []
            while state not in seen:
                seen[state] = len(bits)
                hits = sum((state >> (i-1)) & 1 for i in tail)
                if hits > 1:
                    break
                bit = 1-hits
                bits.append(bit)
                state = (state*2 + bit) & mask
            else:
                period = bits[seen[state]:]
                assert 1 <= len(period) <= (1 << m)
                assert sum(period) * k == len(period)
                assert all(sum(period[(x-i) % len(period)] for i in tile) == 1
                           for x in range(len(period)))
                cycles.append(period)
        if tile == A:
            assert not cycles
        if k == m + 1:
            assert cycles
        for points in subsets(range(7)):
            slots = occupancy(points, tile)
            full = sum(v == k for v in slots.values())
            for s in (0, *slots.values()):
                assert s + full - (s == k) <= len(points)
                for r in range(k+1):
                    assert s*r + k*(s == k) <= k*s + k*(s == r == k)
                    assert s*r <= (k-1)*(s + (r == k)) + (s == r == k)


def multiply(*words):
    """Use signed basis indices and left multiplication in inverse coordinates."""
    result = []
    for word in words:
        for i in word:
            if result and result[-1] == -i:
                result.pop()
            else:
                result.append(i)
    return tuple(result)


def perm(cycles):
    action = {x: x for x in range(19)}
    for cycle in cycles:
        action.update(zip(cycle, cycle[1:] + cycle[:1], strict=True))
    assert len(set(action.values())) == 19
    return action


def check_actions():
    # 0 is B. The D cycles start at 1 and 6, and the S cycles at 11 and 15.
    horizontal = perm([list(range(i, i+5)) for i in (1, 6)] +
                      [list(range(i, i+4)) for i in (11, 15)])
    vertical = perm([[0, 2, 13, 17, 7]])
    action = {1: horizontal, 2: vertical}
    action.update({-i: {v: k for k, v in mapping.items()}
                   for i, mapping in action.items()})

    def apply(word, seed):
        for i in reversed(word):
            seed = action[i][seed]
        return seed

    jumps = {multiply((1,)*j, (d,), (-1,)*i)
             for i, j, d in product(A, A, (-2, 2))}
    assert len(jumps) == 18
    backwards = {tuple(-i for i in reversed(w)) for w in jumps}
    assert jumps == backwards
    blocks = {x: {(1,)*i for i in A} for x in (1, 6, 11, 15)}
    blocks[0] = {()}
    for d in (-2, 2):
        blocks[0].update({(1, d), (1, 1, 1, d), (d, d)})
    assignments = [apply(word, state) for state, block in blocks.items() for word in block]
    assert sorted(assignments) == list(range(19))
    for n in (1, 2, 3, 4, 7, 16, 48):
        totals = []
        for state, block in blocks.items():
            step = 1 if state == 0 else 2
            assert action[step][state] == state
            cell = {multiply(w, (step,)*j) for w in block for j in range(n)}
            assert len(cell) == n * len(block)
            degrees = sum(multiply(g, x) in cell for g in jumps for x in cell)
            assert degrees >= (32 if state == 0 else 18)*(n-1)
            totals.append(degrees)
        degree = Fraction(sum(totals), 19*n)
        assert Fraction(104*(n-1), 19*n) <= degree < Fraction(104, 19)


if __name__ == "__main__":
    check_prices()
    check_histories()
    check_actions()
    print("Packing, price and periodic partition checks passed.")
