"""Finite checks for stable Markov sorting and the conditional energy argument."""

from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial, prod
from random import Random


def sorted_order(bits):
    return tuple(sorted(range(len(bits)), key=bits.__getitem__))


def inverse(order):
    rank = [0] * len(order)
    for i, j in enumerate(order):
        rank[j] = i
    return tuple(rank)


def compose(a, b):
    return tuple(a[j] for j in b)


def arc(order, i, j):
    start = order.index(i)
    end = order.index(j)
    return order[start:end] if start < end else order[start:] + order[:end]


def arc_checks():
    for n in range(2, 8):
        for bits in product(range(2), repeat=n):
            new_order = sorted_order(bits)
            for size in range(2, n + 1):
                for free in combinations(range(n), size):
                    after = tuple(k for k in new_order if k in free)
                    for i, j in combinations(free, 2):
                        if bits[i] != bits[j]:
                            i, j = j, i
                        expected = tuple(k for k in arc(free, i, j)
                                         if (i <= k) == (bits[k] == bits[i]))
                        assert expected == arc(after, i, j)
                        assert all(k not in expected for k in arc(after, j, i))
    print("Cyclic thinning on every free subset through deck size seven passed")


def words(probs, den):
    """Integer weights, first entry for an initial one, then switch probabilities."""
    table = []
    for bits in product(range(2), repeat=len(probs)):
        seed = (bits[0],) + tuple(i ^ j for i, j in zip(bits, bits[1:]))
        weight = prod(p if bit else den - p for bit, p in zip(seed, probs))
        table.append((bits, inverse(sorted_order(bits)), weight))
    assert sum(w for _, _, w in table) == den ** len(probs)
    return table


def exact_energy():
    n, den = 5, 6
    one = words((2, 5, 3, 4, 1), den)
    two = words((5, 2, 1, 3, 4), den)
    kappa = Fraction(1, den)
    for size in range(2, n + 1):
        for free in combinations(range(n), size):
            visible = tuple(i for i in range(n) if i not in free)
            x = {i: 2 * a - size + 1 for a, i in enumerate(free)}
            energy = sum(u*u for u in x.values())
            # Group by the exposed paths. Compute the weighted conditional
            # mean vector on each fiber and then its expected squared norm.
            fibers = defaultdict(lambda: [0] * (n + 1))
            for (_, p, u), (_, q, v) in product(one, two):
                path = tuple((p[i], q[p[i]]) for i in visible)
                row = fibers[path]
                row[n] += u * v
                for i in free:
                    row[q[p[i]]] += u * v * x[i]
            assert sum(z[n] for z in fibers.values()) == den ** (2 * n)
            expected = sum(Fraction(sum(y*y for y in z[:n]), z[n])
                           for z in fibers.values()) / den ** (2 * n)
            for radius in range(1, n):
                local = sum((x[i] - x[j])**2 for i, j in combinations(free, 2)
                            if j - i <= radius)
                c = kappa ** (radius + 1) * (kappa / 3) * 2 * (kappa**3 / 2)**2
                assert expected <= energy - c * local
    print("Conditional energy under heterogeneous words passed")


def survival():
    n, den = 5, 6
    for theta in (1, 3, 5):
        steps = words((den // 2,) + (theta,) * (n - 1), den)
        initial = tuple(range(n))
        states = Counter({(initial, tuple(range(n - 1))): 1})
        forward = Counter({initial: 1})
        for t in range(1, 5):
            following = Counter()
            forward_next = Counter()
            for (p, old), w in states.items():
                for bits, q, v in steps:
                    new = tuple(i for i in old if bits[p[i]] == bits[p[i+1]])
                    r = compose(q, p)
                    assert all(r[i+1] == r[i] + 1 for i in new)
                    following[r, new] += w * v
            for p, w in forward.items():
                for _, q, v in steps:
                    forward_next[compose(inverse(q), p)] += w * v
            counts = Counter()
            back = Counter()
            for (p, a), w in following.items():
                counts[len(a)] += w
                back[inverse(p)] += w
            assert back == forward_next
            p_survives = Fraction(den - theta, den)**t
            total = den ** (n * t)
            for k in range(n):
                assert Fraction(counts[k], total) == (
                    comb(n-1, k) * p_survives**k * (1-p_survives)**(n-1-k))
            group = factorial(n)
            variation = (sum(abs(w * group - total) for w in back.values())
                         + (group - len(back)) * total)
            assert Fraction(variation, 2 * group * total) >= 1 - 6 / ((n-1) * p_survives)
            states, forward = following, forward_next
    print("Inverse law, exact adjacency survival and variation bound passed")


def count_near(free, i, r):
    return bisect_right(free, i+r) - bisect_left(free, i-r)


def shortage(n, free, i):
    return max(0, max((r - 16 * count_near(free, i, r)) / r**0.75
                      for r in range(1, n+1)))


def holes():
    n = 193
    rng = Random(9347)
    for free in (tuple(range(24)) + (n-1,), tuple(range(0, n, 8)),
                 tuple(sorted(rng.sample(range(n), 35)))):
        for _ in range(8):
            bits = [rng.randrange(2) for i in range(n)]
            pi = inverse(sorted_order(bits))
            new = tuple(sorted(pi[i] for i in free))
            for i in free:
                same = tuple(j for j in free if bits[i] == bits[j])
                u = 1
                for R in range(1, n+1):
                    left = range(max(0, i-R), i)
                    right = range(i+1, min(n, i+1+R))
                    error = abs(count_near(same, i, R) - count_near(free, i, R) / 2)
                    for side in (left, right):
                        error = max(error, abs(sum(bits[j] - 0.5 for j in side)))
                    u = max(u, error / (R/2)**0.75)
                for r in range(1, n+1):
                    R = max(0, min(n, int(2 * r - 4 * u * r**0.75)))
                    if R > 0:
                        assert count_near(new, pi[i], r) >= count_near(same, i, R)
                assert shortage(n, new, pi[i]) <= 7/8 * shortage(n, free, i) + 19 * u
    print("Physical radius estimates with long gaps passed")


def alternating():
    for d in range(1, 8):
        n = 2**d
        steps = [inverse(sorted_order([(i + a) % 2 for i in range(n)])) for a in (0, 1)]
        states = {tuple(range(n))}
        for _ in range(d+2):
            states = {compose(q, p) for p in states for q in steps}
            assert len(states) <= n
    print("Alternating endpoint support bound passed")


if __name__ == "__main__":
    arc_checks()
    exact_energy()
    survival()
    holes()
    alternating()
