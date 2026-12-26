"""Exact checks for finite random nets using only the Python standard library.

A vertex set is a bit mask. A draw is a uniformly sampled entry of a tuple
of masks. Repetitions in the tuple give rational weights.
"""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb


def masks(s):
    """All submasks of s, including the empty set."""
    a = s
    while True:
        yield a
        if not a:
            return
        a = (a - 1) & s


def original(n, a):
    """Solomonoff's equation (8), with the initial pair at time zero."""
    laws = [{(0, 1): Q(1)}]
    for _ in range(n):
        step = Counter()
        for (i, j), weight in laws[-1].items():
            draws = a * (j - i)
            for k in range(n - j + 1):
                ways = sum(
                    (-1) ** (k - h) * comb(k, h) * (j + h) ** draws
                    for h in range(k + 1)
                )
                assert ways >= 0
                if ways:
                    step[j, j + k] += weight * Q(comb(n - j, k) * ways, n**draws)
        assert sum(step.values()) == 1
        laws.append(step)
    assert all(i == j for i, j in laws[-1])
    return laws


@cache
def occupancy(outside, draws, packets):
    """Law of the exact set newly seen, by inversion of containment probabilities."""
    denominator = len(packets) ** draws
    probabilities = []
    for hit in masks(outside):
        ways = 0
        for allowed in masks(hit):
            forbidden = outside ^ allowed
            safe = sum(not (packet & forbidden) for packet in packets)
            ways += (-1) ** (hit ^ allowed).bit_count() * safe**draws
        assert ways >= 0
        if ways:
            probabilities.append((hit, Q(ways, denominator)))
    assert sum(p for _, p in probabilities) == 1
    return probabilities


def frontier(seed, degrees, packets):
    """Sample labels without replacement on first exposing a frontier."""
    n = len(degrees)
    universe = (1 << n) - 1
    state = {(seed, seed, degrees): Q(1)}
    laws = [{seed: Q(1)}]
    for _ in range(n):
        step = Counter()
        marginal = Counter()
        for (seen, fresh, pool), weight in state.items():
            remaining = len(pool) - fresh.bit_count()
            assert remaining == n - seen.bit_count()
            # Equal degrees still have distinct labels.
            choices = Counter(combinations(pool, remaining))
            for rest, count in choices.items():
                prob = weight * Q(count, comb(len(pool), remaining))
                draws = sum(pool) - sum(rest)
                for hit, mass in occupancy(universe ^ seen, draws, packets):
                    step[seen | hit, hit, rest] += prob * mass
                    marginal[seen | hit] += prob * mass
        assert sum(marginal.values()) == 1
        state = step
        laws.append(marginal)
    assert laws[-1] == laws[-2]
    return laws


def enumerate_nets(seed, degrees, packets):
    """Enumerate assignments and labelled draws, then trace each fixed graph."""
    n = len(degrees)
    laws = [Counter() for _ in range(n + 1)]
    assignments = set(permutations(degrees))
    denominator = len(assignments) * len(packets) ** sum(degrees)
    for d in sorted(assignments):
        sources = [i for i in range(n) for _ in range(d[i])]
        for destinations in product(packets, repeat=sum(d)):
            rows = [0] * n
            for u, choice in zip(sources, destinations):
                rows[u] |= choice
            seen = seed
            for law in laws:
                law[seen] += 1
                old = seen
                for u, row in enumerate(rows):
                    if old & (1 << u):
                        seen |= row
    return [{s: Q(count, denominator) for s, count in law.items()} for law in laws]


def sizes(law):
    values = Counter()
    for mask, p in law.items():
        values[mask.bit_count()] += p
    return values


def hit(law, target):
    return sum((p for seen, p in law.items() if seen & target), Q(0))


def uniform(n):
    return tuple(1 << i for i in range(n))


def check_original():
    for n in range(1, 5):
        for a in range(3):
            pairs = original(n, a)
            laws = frontier(1, (a,) * n, uniform(n))
            assert laws == enumerate_nets(1, (a,) * n, uniform(n))
            for pair, law in zip(pairs, laws):
                marginal = Counter()
                for (_, j), p in pair.items():
                    marginal[j] += p
                assert marginal == sizes(law)
    pairs = original(4, 2)
    assert pairs[3][3, 4] == Q(315, 2048)
    terminal = [pairs[4][i, i] for i in range(1, 5)]
    assert terminal == [Q(i, 256) for i in [16, 36, 81, 123]]
    gamma = sum(i * p for i, p in enumerate(terminal, 1)) / 4
    assert gamma == Q(823, 1024)
    print("The uniform net with N = 4 and a = 2 has weak connectivity", gamma)


def allocations(n, total):
    return [
        d for d in combinations_with_replacement(range(total + 1), n)
        if sum(d) == total
    ]


def check_model(n, packets, budgets):
    universe = (1 << n) - 1
    for total in budgets:
        for seed in range(1, universe):
            s = seed.bit_count()
            laws = {}
            for d in allocations(n, total):
                laws[d] = frontier(seed, d, packets)
                assert laws[d] == enumerate_nets(seed, d, packets)
            for target in masks(universe ^ seed):
                if not target:
                    continue
                q = Q(sum(not (packet & target) for packet in packets), len(packets))
                for t in range(1, n + 1):
                    probs = {d: hit(law[t], target) for d, law in laws.items()}
                    for d, prob in probs.items():
                        if d[-1] == total:
                            assert prob == Q(s, n) * (1 - q**total)
                        if s == n - 1:
                            assert n * (1 - prob) == sum(q ** (total - x) for x in d)
                        if 0 < q < 1:
                            assert (prob == max(probs.values())) == (d[-1] - d[0] <= 1)
                            assert (prob == min(probs.values())) == (d[-1] == total)
                        for j, i in combinations(range(n), 2):
                            if d[j] == d[i]:
                                continue
                            a, b = d[i] - 1, d[j]
                            m = total - a - 1 - b
                            e = list(d)
                            e[i], e[j] = a, b + 1
                            change = probs[tuple(sorted(e))] - prob
                            factor = Q(s * target.bit_count(), n * (n - 1))
                            bound = factor * q ** (m + b) * (1 - q) * (1 - q ** (a - b))
                            assert change >= bound >= 0
                            if s == n - 1:
                                assert change == bound
                            if b < a and 0 < q < 1:
                                assert change > 0


def check_tail():
    concentrated = sizes(enumerate_nets(1, (2, 0, 0, 0), uniform(4))[-1])
    balanced = sizes(enumerate_nets(1, (1, 1, 0, 0), uniform(4))[-1])
    assert concentrated[3] == Q(3, 32) and balanced[3] == Q(1, 16)
    assert sum(k * balanced[k] for k in balanced) > sum(k * concentrated[k] for k in concentrated)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check_original()
    check_model(4, uniform(4), range(5))
    check_model(3, (0, 1, 1, 2, 4, 3, 7), range(5))
    check_model(3, (1, 3), range(5))
    check_tail()
    print("All exact comparisons passed.")
