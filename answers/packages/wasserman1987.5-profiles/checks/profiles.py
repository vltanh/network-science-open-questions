"""Exact comparisons for binary directed dyads on small networks."""
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import prod, sqrt

FLIP = (0, 2, 1, 3)


def partitions(n, k, z=()):
    """Canonical label vectors with at most k nonempty classes."""
    if n == len(z):
        yield z
        return
    for a in range(min(k, max(z, default=-1) + 2)):
        yield from partitions(n, k, z + (a,))


@cache
def templates(k):
    result = []
    for c in partitions(k*k, k*k):
        rev = {}
        for i, color in enumerate(c):
            mirror = c[(i % k) * k + i // k]
            if rev.setdefault(color, mirror) != mirror:
                break
        else:
            assert all(rev[rev[t]] == t for t in rev)
            result.append((c, tuple(rev[t] for t in range(len(rev)))))
    return result


def cells(z, data):
    k = max(z) + 1
    assert len(data) == len(z) * (len(z)-1) // 2
    cnt = [[0]*4 for _ in range(k*k)]
    for (i, j), s in zip(combinations(range(len(z)), 2), data):
        cnt[z[i]*k+z[j]][s] += 1
        cnt[z[j]*k+z[i]][FLIP[s]] += 1
    return cnt


def fit(cnt, c):
    groups = [[0]*4 for _ in range(max(c)+1)]
    for v, t in zip(cnt, c):
        for a, amount in enumerate(v):
            groups[t][a] += amount
    return [tuple(Q(n, sum(g)) if sum(g) else Q(1, 4) for n in g) for g in groups]


def likelihood2(cnt, c, probs):
    return prod(probs[t][a]**d for t, v in zip(c, cnt)
                for a, d in enumerate(v) if d)


def scores(n, data, max_blocks, price):
    """Scores use the likelihood squared and a per-color divisor price squared."""
    for z in partitions(n, max_blocks):
        k = max(z) + 1
        tab = cells(z, data)
        trivial = tuple(range(k*k))
        f = fit(tab, trivial)
        saturated = likelihood2(tab, trivial, f)
        for c, rev in templates(k):
            p = fit(tab, c)
            assert all(p[t][a] == p[rev[t]][FLIP[a]] for t in range(len(p)) for a in range(4))
            l2 = likelihood2(tab, c, p)
            assert 0 < l2 <= saturated
            raw = prod(p[c[z[i]*k+z[j]]][s] for (i, j), s in zip(combinations(range(n), 2), data))
            assert l2 == raw**2
            factor = prod((f[i][a] / p[c[i]][a])**d for i, v in enumerate(tab)
                          for a, d in enumerate(v) if d)
            assert saturated == l2 * factor
            yield z, c, saturated, l2 / price**(2*len(p))


def maxima(n, data, max_blocks, price):
    pool = list(scores(n, data, max_blocks, price))
    u = max(item[2] for item in pool)
    v = max(item[3] for item in pool)
    separate = {z for z, _, f, _ in pool if f == u}
    joint = {(z, c) for z, c, _, g in pool if g == v}
    return separate, joint, u, v


def test_affinity():
    p = ((Q(1, 3), Q(2, 3), Q(0)), (Q(1, 2), Q(1, 4), Q(1, 4)))
    q = ((Q(1, 4), Q(1, 4), Q(1, 2)), (Q(0), Q(1), Q(0)))
    factor = prod(sum(sqrt(x*y) for x, y in zip(a,b)) for a,b in zip(p,q))
    def likelihood(r, z):
        return prod(u[i] for u,i in zip(r,z))
    outcomes = list(product(range(3), repeat=2))
    assert abs(factor - sum(sqrt(likelihood(p,z)*likelihood(q,z)) for z in outcomes)) < 1e-12
    for price in (Q(1, 4), Q(1), Q(3)):
        risk = sum(likelihood(p,z) for z in outcomes
                   if price * likelihood(p,z) <= likelihood(q,z))
        assert risk * sqrt(price) <= factor + 1e-12


def run():
    data = (1,0,2,1,0,2,2,1,1,2,2,2,0,2,3)
    separate, joint, _, v = maxima(6, data, 2, Q(2))
    z0, z1 = (0,0,0,1,1,0), (0,0,0,0,1,1)
    assert separate == {z0}
    assert joint == {(z1, (0,0,0,1))}
    u, c = max((g,c) for z,c,_,g in scores(6, data, 2, Q(2)) if z == z0)
    assert c == (0,1,1,2) and v > u
    print("Separate", z0, c, "joint", next(iter(joint)), "squared score ratio", float(v/u))
    flipped = tuple(FLIP[a] for a in data)
    assert maxima(6, flipped, 2, Q(2))[:2] == (separate, joint)
    for data in product(range(4), repeat=3):
        maxima(3, data, 2, Q(2))
    # The three vertices are singletons, so diagonal cells have no observations.
    for c, rev in templates(3):
        tab = cells((0, 1, 2), (1, 2, 0))
        p = fit(tab, c)
        assert all(p[t][a] == p[rev[t]][FLIP[a]] for t in range(len(p)) for a in range(4))
    test_affinity()
    print("Profile and affinity checks passed.")


if __name__ == '__main__':
    run()
