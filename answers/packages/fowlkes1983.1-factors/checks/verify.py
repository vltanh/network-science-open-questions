"""Exact checks for profiles, merge sequences and the uniform-column reduction."""

from collections import Counter
from functools import cache
from itertools import combinations_with_replacement
from random import Random

from factors import Histogram, bounds, compare, curve, greedy, pairs


def parts(n, top=None):
    if n == 0:
        yield ()
    else:
        for x in range(min(n, top or n), 0, -1):
            for rest in parts(n - x, x):
                yield (x, *rest)


def rows(n, q):
    if n == 0:
        yield (0,) * len(q)
    elif q:
        for x in range(max(0, n - sum(q[1:])), min(n, q[0]) + 1):
            for rest in rows(n - x, q[1:]):
                yield (x, *rest)


@cache
def optimum(p, q):
    if not p:
        assert not q
        return 0
    if p[0] == 1:
        return 0
    return max(
        sum(map(pairs, r)) +
        optimum(p[1:], tuple(sorted((y - x for x, y in zip(r, q) if x < y), reverse=True)))
        for r in rows(p[0], q)
    )


def slow_weight(t, x):
    if x < t:
        return 0
    def spare(z):
        return max((c for c in range(z // 3 + 1) if z - 3*c not in (1, 2)), default=0)
    z = 3*x
    if (t, x) == (2, 3):
        z -= 1
    if t == 3:
        z += spare(x)
    if (t, x) == (4, 6):
        z -= 2
    if t == x >= 7:
        z -= spare(x)
    return z


def groups(p):
    return [i for i, x in enumerate(p) for _ in range(x)]


def check_profiles():
    for n in range(1, 11):
        for p, q in combinations_with_replacement(parts(n), 2):
            optimum_score = optimum(p, q)
            g = greedy(p, q)
            r, c = Counter(), Counter()
            for i, j, x in g:
                r[i] += x
                c[j] += x
            assert tuple(map(r.get, range(len(p)))) == p
            assert tuple(map(c.get, range(len(q)))) == q
            achieved = sum(pairs(x) for _, _, x in g)
            u, w = bounds(Histogram(p), Histogram(q))
            xs = sorted(x for x in p for _ in range(x))
            ys = sorted(y for y in q for _ in range(y))
            assert u == sum(min(x, y)-1 for x, y in zip(xs, ys))
            assert w == sum(min(sum(slow_weight(t, x) for x in side) for side in [p, q])
                            for t in range(2, n+1))
            assert 2*u <= 3*achieved and w <= 4*achieved
            assert achieved <= optimum_score <= u and 3*optimum_score <= w
            if len(p) == len(q) < n:
                assert n - len(p) <= optimum_score
                k = len(p) - min(p.count(1), q.count(1))
                assert optimum_score == optimum(p[:k], q[:k])
                hit = compare(groups(p), groups(q))
                a, b = hit.factors()
                assert 0 < a <= 1 and 0 <= b <= 1
                assert (a == 1) == (p == q)
                assert a * b * b * hit.left * hit.right == hit.common**2
                assert (3*optimum_score == 2*u) == any(
                    set(l) <= {1, 2} and set(r) <= {1, 3}
                    for l, r in [(p, q), (q, p)])
    assert compare("aabb", "cccd").scaled == 8
    assert compare("aabb", "cdcd").common == 0
    try:
        compare("ab", "cd").factors()
    except ValueError:
        pass
    else:
        raise AssertionError("undefined normalization")


def dendrogram(n, rng):
    active = {i: [i] for i in range(n)}
    merges = []
    levels = {}
    labels = list(range(n))
    for z in range(n, 2*n-1):
        i, j = rng.sample(list(active), 2)
        merges.append((i, j))
        active[z] = active.pop(i) + active.pop(j)
        for leaf in active[z]:
            labels[leaf] = z
        levels[len(active)] = labels[:]
    return merges, levels


def check_curves():
    rng = Random(1983)
    for n in [1, 2, 4, 7, 17, 62, 191]:
        for _ in range(4):
            a, p = dendrogram(n, rng)
            b, q = dendrogram(n, rng)
            for k, cut in curve(n, a, b):
                assert cut == compare(p[k], q[k])
                if n <= 62:
                    assert cut.common == sum(i != j and p[k][i] == p[k][j] and
                                             q[k][i] == q[k][j]
                                             for i in range(n) for j in range(n))
                if k == 1:
                    assert cut.factors() == (1, 1)


@cache
def fits(parts, capacity):
    if not parts:
        return True
    return any(fits(parts[1:], capacity[:i] + (x - parts[0],) + capacity[i+1:])
               for i, x in enumerate(capacity) if x >= parts[0])


def check_reduction():
    for items, yes in [((6, 5, 4) * 2, True), ((6, 6, 6, 4, 4, 4), False)]:
        b, x = 15, 31
        assert fits(items, (b, b)) == yes
        forced = (x,) * len(items) + (x-b, x-b) + items
        assert fits(forced, (x,) * (len(items)+2)) == yes
    for cap in range(1, 14):
        for s in range(1, 2*cap):
            target = (cap, s-cap) if cap < s else (s,)
            for p in parts(s, cap):
                assert (sum(map(pairs, p)) >= sum(map(pairs, target))) == (p == target)


if __name__ == "__main__":
    check_profiles()
    check_curves()
    check_reduction()
    print("Exact profiles, greedy certificates, merge sequences and reduction checks passed.")
