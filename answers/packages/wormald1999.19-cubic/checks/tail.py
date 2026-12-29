"""Finite exact checks for the cubic process, using only the standard library."""

from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb


PAIRS = tuple(combinations(range(4), 2))
FULL = (1 << len(PAIRS)) - 1


def bits(mask):
    return [1 << i for i in range(len(PAIRS)) if mask & (1 << i)]


def endpoints(mask):
    return {v for i, edge in enumerate(PAIRS) if mask & (1 << i) for v in edge}


def table(rounds):
    """Solve the tail recurrence and check the integrating factor exactly."""
    previous = [Fraction(1)] * (FULL + 1)
    g = [Fraction(1)] * (FULL + 1)
    transformed = [Fraction(1)] * (FULL + 1)
    for j in range(1, rounds + 1):
        d = j * (2 * j - 1)
        current = []
        for u in range(FULL + 1):
            norm = d + 2 * j * len(endpoints(u)) + u.bit_count()
            source = sum(current[u ^ bit] for bit in bits(u))
            value = (d * previous[u] + source) / norm
            assert 0 < value <= 1
            transformed[u] += g[u] * source / d
            g[u] *= Fraction(norm, d)
            assert g[u] * value == transformed[u]
            current.append(value)
        assert current[0] == 1
        yield j, current
        previous = current


@cache
def direct(left, right):
    """Enumerate the next pair on active vertices, rejecting crossings."""
    good = []
    total = 0
    for a, b in combinations(sorted(endpoints(left)) + list(right), 2):
        if b < 4:
            bit = 1 << PAIRS.index((a, b))
            if not left & bit:
                continue
            good.append(direct(left ^ bit, right))
        elif a >= 4:
            good.append(direct(left, tuple(x for x in right if x not in (a, b))))
        total += 1
    if not total:
        assert not left and not right
        return Fraction(1)
    return sum(good, Fraction(0)) / total


@cache
def split_eight(u, v):
    """Probability of no crossing between specified four-sets at order eight."""
    if not u and not v:
        return Fraction(1)
    good = sum(split_eight(u ^ bit, v) for bit in bits(u))
    good += sum(split_eight(u, v ^ bit) for bit in bits(v))
    return good / (u.bit_count() + v.bit_count() + len(endpoints(u)) * len(endpoints(v)))


@cache
def reserve_four(u):
    """Only the first four-set may receive edges until its completion."""
    if not u:
        return Fraction(1)
    return sum(reserve_four(u ^ bit) for bit in bits(u)) / (
        u.bit_count() + 4 * len(endpoints(u)) + 6
    )


def test_reservation():
    # For n=8, cubic disconnection means precisely two disjoint cliques.
    reserved = comb(8, 4) * reserve_four(FULL)
    disconnected_and_cubic = comb(8, 4) // 2 * split_eight(FULL, FULL)
    assert 0 < reserved < disconnected_and_cubic < 1
    print("n=8 joint probability", disconnected_and_cubic)
    print("n=8 reservation event", reserved)


def test_tail():
    for j, values in table(64):
        if j <= 4:
            for u, value in enumerate(values):
                assert direct(u, tuple(range(4, 4 + 2 * j))) == value
        if j in (1, 4, 16, 64):
            print(f"j={j} finite scaled tail {float(j**4 * values[FULL]):.12g}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    test_reservation()
    test_tail()
