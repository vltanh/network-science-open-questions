"""Exact checks of the entropy examples and the Hamming block coefficients."""

from collections import Counter
from fractions import Fraction
from itertools import product

from ladder import ed, masses, rail, rung


def variable_ladder(h, a):
    n = 2 * h + 1
    b = {}
    for i in range(1, h + 1):
        b[rung(i)] = 2 * (a - 1) * a ** (h - i)
        for s in (0, 1):
            b[rail(i, s)] = 2 * a ** (h - i + 1)
    z, x = masses(n, b)
    ed(n, z, x, 12 * a * n)
    assert sum(x.values()) * 6 >= z * h
    assert sum(x[rail(i, s)] * (h - i + 1)
               for s in (0, 1) for i in range(1, h + 1)) * 72 >= h * h * z
    w = sum(x.values())
    assert z * 12 * n <= 256 * w
    q = 256 * a * w
    scaled = {e: (q + z) * v for e, v in x.items()}
    ed(n, z * q, scaled, 12 * a * n * 2)


def cube_patterns(h, limit):
    """Tabulate free vertex sets and block defects up to a total defect bound."""
    layers = {(frozenset([0]), ()): 1}
    for j in range(h):
        r = 3 ** j
        following = Counter()
        by_loss = [[] for _ in range(limit + 1)]
        for (holes, defects), count in layers.items():
            by_loss[sum(defects)].append((holes, defects, count))
        for losses in product(range(limit + 1), repeat=3):
            if sum(losses) > limit:
                continue
            for left, middle, right in product(*(by_loss[l] for l in losses)):
                a, b, c = left[0], middle[0], right[0]
                holes = a | {r + i for i in b} | {2 * r + i for i in c}
                low = tuple(map(sum, zip(left[1], middle[1], right[1])))
                count = left[2] * middle[2] * right[2]
                choices = []
                for i in (a & b) | (b & c) | (a & c):
                    options = [()]
                    for u, v in ((i, r + i), (i, 2 * r + i), (r + i, 2 * r + i)):
                        if u in holes and v in holes:
                            options.append((u, v))
                    choices.append(options)
                for picks in product(*choices):
                    free = holes.difference(*picks)
                    d = len(free) // 2
                    if d + sum(low) <= limit:
                        following[free, low + (d,)] += count
        layers = following
    counts = Counter()
    for (_, defects), count in layers.items():
        counts[defects] += count
    return counts


def cube_coefficients(h, limit):
    n = 3 ** h
    a = [Fraction(2 * n, 9 * 3 ** i) for i in range(1, h)] + [Fraction(n, 9)]
    counts = cube_patterns(h, limit)
    normal = counts[(0,) * h]
    assert normal > 0
    for j, target in enumerate(a):
        vector = tuple(int(k == j) for k in range(h))
        assert counts[vector] == normal * target
    tail = Counter()
    for vector, amount in counts.items():
        tail[sum(vector)] += amount
    for k, v in tail.items():
        assert v <= normal * (2 * n) ** (13 * k)
    if h <= 2:
        # All profiles are included. Test the signs on each box face.
        assert limit >= sum(n // (3 ** j) * (3 ** j - 1) // 2 for j in range(1, h+1))
        r = (2 * n) ** 36
        for rs in product((r // 2, r, 2 * r), repeat=h):
            w = {}
            for vector, amount in counts.items():
                v = Fraction(amount)
                for g, d in zip(rs, vector):
                    v /= g ** d
                w[vector] = v
            denom = sum(w.values())
            for j, g in enumerate(rs):
                mean = sum(d[j] * v for d, v in w.items()) / denom
                assert 3 * a[j] <= 4 * g * mean <= 5 * a[j]


def cube_uniform(h):
    n = 3 ** h
    r = (2 * n) ** 36
    den = 9 * r * n
    a = [0] + [2 * n // (3 ** i) for i in range(1, h)] + [n]
    copies = [den // (3 ** i) - (a[i] - a[i-1]) for i in range(1, h+1)]
    assert all(u > v for u, v in zip(copies, copies[1:] + [0]))
    slack = [Fraction(den - 2 * sum(copies), den)]
    for j in range(1, h + 1):
        size = 3 ** j
        cut = Fraction(2 * size * sum(copies[:j]), den * (size - 1))
        slack.append(1 - cut)
    assert min(slack) == Fraction(4, 9 * r * (n // 3 - 1))
    if h == 2:
        x = {}
        for v in range(n):
            for j, c in enumerate(copies):
                d = (v // (3 ** j)) % 3
                for i in range(d + 1, 3):
                    w = v + (i-d) * (3 ** j)
                    x[(1 << v) | (1 << w)] = c
        ed(n, den, x, 1 / min(slack))


def near_perfect_matchings(h):
    """Generate maximal size matchings by direct recursion on edges."""
    n = 2 * h + 1
    edges = [e for i in range(1, h+1) for e in (rung(i), rail(i, 0), rail(i, 1))]

    def extend(mask, missed, chosen):
        if not mask:
            assert missed
            yield set(chosen)
            return
        first = mask & (-mask)
        if not missed:
            yield from extend(mask ^ first, True, chosen)
        for e in edges:
            if e & first and mask & e == e:
                yield from extend(mask ^ e, missed, chosen + [e])

    return extend((1 << n) - 1, False, [])


def variation(h):
    n = 2 * h + 1
    for t in (Fraction(1, 8 * n), Fraction(1, 64 * n ** 2)):
        f = [Fraction(1), 1 - t]
        for i in range(1, h):
            f.append((1-t) * f[-1] + t * f[-2])
        prefix = [0] + [f[i] + 2 * sum(f[:i]) for i in range(h+1)]
        z = prefix[-1]
        q = [Fraction(0)] + [t * prefix[i] * f[h-i-1] / z
                              for i in range(1, h)] + [Fraction(0)]
        rates = [sum(2*f[h-j] for j in range(i, h+1))/z + 2*q[i-1]
                 for i in range(1, h+1)]
        v = [1] + rates + [0]
        assert all(x >= y for x, y in zip(v, v[1:]))
        delta = sum(abs(q[i] - q[i-1]) for i in range(1, h+1))
        assert delta <= 4*t
        m_weights = []
        for m in near_perfect_matchings(h):
            d = 0
            r = 0
            for i in range(1, h+1):
                if rung(i) in m:
                    r += 1
                elif rail(i, 0) in m and rail(i, 1) in m:
                    d += 1
            assert len(m) == h
            m_weights.append((m, (1-t)**r * t**d, d))
        assert sum(weight for _, weight, _ in m_weights) == z
        assert sum(weight for _, weight, d in m_weights if d) * 24 >= h * t * z
        for i in range(1, h+1):
            for side in (0, 1):
                assert sum(w for m, w, _ in m_weights if rail(i, side) in m) == z * v[i] / 2
            r_mass = sum(w for m, w, _ in m_weights if rung(i) in m)
            assert r_mass == z * (1 - v[i] + q[i-1] - q[i])


def verify():
    for h in range(1, 7):
        for a in (2, 3, 5, 128):
            variable_ladder(h, a)
    for h in range(2, 11):
        variation(h)
    cube_coefficients(1, 1)
    cube_coefficients(2, 7)
    cube_coefficients(3, 2)
    for h in range(2, 20):
        cube_uniform(h)
    print("Ladder, variation and Hamming graph checks passed.")


if __name__ == "__main__":
    verify()
