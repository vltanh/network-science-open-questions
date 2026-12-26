"""Exact finite checks for exits, confinement, thinning and structural examples."""
from fractions import Fraction as Q
from itertools import combinations, product


def subsets(s):
    for size in range(len(s), -1, -1):
        yield from map(frozenset, combinations(sorted(s), size))


def bond(u, v, reverse=False):
    return ((u, v), (v, u)) if reverse else ((u, v),)


def coins(edges, p):
    for bits in product((False, True), repeat=len(edges)):
        r = sum(bits)
        yield [e for e, yes in zip(edges, bits) if yes], p**r * (1 - p)**(len(bits)-r)


def walk(opened, allowed, seeds):
    seen = set(seeds)
    todo = list(seeds)
    while todo:
        u = todo.pop()
        if u not in allowed:
            continue
        for b in opened:
            for v, w in b:
                if v == u and w not in seen:
                    seen.add(w)
                    todo.append(w)
    return seen


def coefficients(edges, p, inside, boundary):
    def col(c, t):
        if not c <= t:
            return Q(0)
        k = sum(any(u in c and v in t-c for u, v in e) for e in edges)
        return (1-p)**k

    def solve(goal):
        weights = {}
        for c in subsets(inside):
            weights[c] = goal(c) - sum(col(c, t)*a for t, a in weights.items())
        for c in weights:
            assert sum(col(c, t)*a for t, a in weights.items()) == goal(c)
        return {x: sum(a for t, a in weights.items() if x in t) for x in inside}

    return solve(lambda c: sum(col(c, inside)-col(c, inside | {y}) for y in boundary)), \
        solve(lambda c: col(c, inside | boundary))


def check_cuts():
    edges = [bond(0, 1, True), bond(0, 1), bond(2, 0), bond(1, 2), bond(1, 3),
             bond(3, 1), bond(2, 4, True), bond(3, 4), bond(3, 5), bond(4, 5, True)]
    for p in [Q(0), Q(1, 4), Q(3, 5), Q(1)]:
        runs = list(coins(edges, p))
        assert sum(mass for _, mass in runs) == 1
        for inner in [frozenset([0]), frozenset(range(3)), frozenset(range(4)), frozenset(range(5))]:
            outer = frozenset(range(6)) - inner
            exits, stay = coefficients(edges, p, inner, outer)
            for x in inner:
                hits = [(len(outer & walk(o, inner, {x})), mass) for o, mass in runs]
                assert exits[x] == sum(k*w for k, w in hits)
                assert stay[x] == sum(w for k, w in hits if not k)
    # A path may visit more vertices than the distance of its target.
    allowed = {0, 1, 2, 3}
    detour = [bond(0, 1), bond(1, 2), bond(2, 3), bond(3, 5)]
    ambient = detour + [bond(1, 3)]
    assert ball(ambient, 0, 2) == allowed and 5 in ball(ambient, 0, 3)
    assert 5 in walk(detour, allowed, {0})
    assert 5 not in walk(detour, allowed - {2}, {0})


def ball(edges, x, r):
    reached = {x}
    for _ in range(r):
        reached |= {v for e in edges for u, v in e if u in reached}
    return reached


def check_restart():
    # The independent mask changes p' to p even for two-way bonds.
    v = set(range(5))
    edges = [bond(0, 1, True), bond(1, 2), bond(0, 3), bond(3, 1),
             bond(1, 4, True), bond(4, 2), bond(3, 4)]
    p, r = Q(1, 5), 2
    upper = Q(21, 100)
    mask = p/upper
    assert all(ball(edges, x, r-1) <= ball(edges, x, r) for x in v)
    inner = {x: ball(edges, x, r-1) for x in v}
    layer = {x: ball(edges, x, r)-inner[x] for x in v}
    cap = max(map(len, layer.values()))
    runs = list(coins(edges, p))
    f = max(sum(len(layer[x] & walk(o, inner[x], {x}))*m for o, m in runs) for x in v)
    b, a = Q(2), Q(53, 50)
    w = 1 + (b**cap-1)*f/cap
    assert f < 1 and w*a**(r*cap) <= b and a*mask > 1
    for seeds in subsets(v):
        area = set().union(*(inner[x] for x in seeds))
        moment = sum(a**len(walk(o, v, seeds))*mass for o, mass in runs)
        assert moment <= w**len(seeds)*a**len(area)
        if len(seeds) == 1:
            thinned = Q(0)
            for o, mass in coins(edges, upper):
                wet = walk(o, v, seeds)
                kept = sum(z for t, z in coins(o, mask) if walk(t, v, seeds) == wet)
                assert kept >= mask**(len(wet)-1)
                thinned += (a*mask)**len(wet)*mass
            assert thinned <= moment


def check_structures():
    ray = [bond(i, i+1) for i in range(1, 8) for _ in range(2*i)]
    for p in (Q(0), Q(2, 5), Q(1)):
        for x in range(1, 4):
            s = {x, x+1, x+2}
            exits, stay = coefficients(ray, p, s, {x+3})
            prob = Q(1)
            for i in s:
                prob *= 1-(1-p)**(2*i)
            assert exits[x] == prob == 1-stay[x]
    diamond = [bond(0, 1), bond(0, 2), bond(1, 3), bond(2, 3)]
    assert coefficients(diamond, Q(1, 2), {0, 1, 2}, {3})[0][0] == Q(7, 16)
    for d in range(2, 12):
        p = Q(1, d-1)
        for n in range(1, 12):
            assert d*(d-1)**(n-1)*p**n == 1+p
    a = b = Q(1)
    for n in range(1, 25):
        a, b = Q(2, 4)*b, Q(8, 4)*a
        assert max(a, b) == 1+n % 2


if __name__ == "__main__":
    check_cuts()
    check_restart()
    check_structures()
    print("Cut prices, distinct exits, confinement, restart, thinning and structural examples agree.")
