"""Exact finite tests of the weighted star, isolated cycle and mark identities."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import prod


def masks(d, size):
    return [sum(1 << j for j in c) for c in combinations(range(d), size)]


def has(s, e):
    return s & e == e


def independent(d, p):
    return [p**s.bit_count() * (1-p)**(d-s.bit_count()) for s in range(1 << d)]


def star(d, t, h):
    """Return masses and square root factors, including the balancing empty mass."""
    q = t / (1-t)
    scale = [Q(1) for _ in range(1 << d)]
    for e in masks(d, 2):
        scale[e] -= q * sum(v for f, v in h.items() if has(f, e))
    for f, v in h.items():
        scale[f] += v
    mass = [a*s*s for a, s in zip(independent(d, t), scale)]
    mass[0] += 1 - sum(mass)
    assert min(scale) > 0 and min(mass) > 0 and sum(mass) == 1
    return mass, scale


def value(t, scale, e, s):
    if not e:
        return Q(1)
    return Q(has(s, e)) / (t**2 * scale[s])


def perturbation():
    for d in range(3, 7):
        t = Q(2, 5)
        q = t / (1-t)
        pairs, triples = masks(d, 2), masks(d, 3)
        links = {3, 12} if d >= 4 else {3}
        h = {f: Q(1, 17*d) + Q(any(has(f, e) for e in links), 17) for f in triples}
        mass, scale = star(d, t, h)
        base = independent(d, t)
        for e, g in product([0, *pairs], repeat=2):
            observed = sum(a * value(t, scale, e, s) * value(t, scale, g, s)
                           for s, a in enumerate(mass) if has(s, e | g))
            assert observed == t**(-(e & g).bit_count())
        for colors in product(range(3), repeat=d):
            red, blue = [sum(1 << i for i, c in enumerate(colors) if c == j)
                         for j in (1, 2)]
            if not red or not blue:
                continue
            good = [e for e in pairs if e & red and e & blue]
            mult = {f: sum(has(f, e) for e in good) for f in triples if f & red and f & blue}
            double = {f for f in mult if mult[f] == 2}
            assert 2*len(double) == len(good) * (red.bit_count()+blue.bit_count()-2)
            delta = sum(a-b for s, (a, b) in enumerate(zip(mass, base)) if s & red and s & blue)
            linear = -2 * sum(h[f] for f in double)
            fans = sum(sum(v for f, v in h.items() if has(f, e))**2 for e in good)
            square = sum(h[f]**2 for f in mult)
            assert delta == base[7] * (linear + square + q*fans)
            assert delta <= base[7] * (linear + (1+2*(d-2)*q)*square)


def explicit_constant():
    delta = Q(1, 10**6)
    eps = Q(1, 250)
    for p in (Q(1, 5), Q(3, 10)-delta, Q(3, 10), Q(2, 5), Q(1, 2)):
        r, t = p-delta, p+delta
        c = Q(9, 10) if t <= Q(3, 10) else Q(7, 10)
        ratio = t/(1-t)
        bound = 4*(1+4*ratio)
        mass, _ = star(6, t, dict.fromkeys(masks(6, 3), eps))
        ratios = [a/b for a, b in zip(mass, independent(6, t))]
        assert ratios[0] == 1 + ratio**3*(80*eps - (240*ratio+20)*eps**2)
        assert min(ratios) >= c*max(ratios)
        for law in (mass, independent(6, r)):
            for pair in masks(6, 2):
                for s, a in enumerate(law):
                    incoming = sum(law[u] for u in range(64)
                                   if has(s, u) and has(u | pair, s))
                    assert c*r*r*incoming <= a
        assert 3*c*r*r - bound*eps >= Q(1, 20)
        assert eps*(3*c*r*r - bound*eps)*t**2*(1-t)**3 >= 4*delta


def square_network():
    # Source and target are the first two white vertices of a complete bipartite graph.
    # The interior black stars have the same three white neighbors.
    paths = [(3, 0), (0, 3), (5, 6), (6, 5)]
    r, t, eps = Q(2, 5), Q(2, 5) + Q(1, 10**5), Q(1, 100)
    ref = independent(3, r)
    fixed, scale = star(3, t, {7: eps})
    coeff = [Q(4, 5), Q(-1, 5), Q(3, 5), Q(-1, 5)]
    assert sum(coeff) == 1
    def crossed(a, b):
        return any(has(a, e) and has(b, g) for e, g in paths)
    def prob(left, right):
        return sum(x*y for a, x in enumerate(left) for b, y in enumerate(right) if crossed(a, b))
    assert prob(ref, ref) > prob(fixed, ref) > prob(fixed, fixed)
    for conditional in (False, True):
        observed = [Q(0)] * len(paths)
        second = Q(0)
        probability = Q(0)
        for a, left in enumerate(fixed):
            right, other = star(3, t, {7: eps*(1 + (conditional and a == 5))})
            for b, weight in enumerate(right):
                y = [value(t, scale, e, a)*value(t, other, g, b) for e, g in paths]
                assert bool(any(y)) == crossed(a, b)
                probability += left*weight*crossed(a, b)
                second += left*weight*sum(x*z for x, z in zip(coeff, y))**2
                for i, x in enumerate(y):
                    observed[i] += left*weight*x
        assert all(x == 1 for x in observed)
        kernel = sum(x*y*t**(-(e & f).bit_count() - (g & k).bit_count())
                     for (e, g), x in zip(paths, coeff) for (f, k), y in zip(paths, coeff))
        assert second == kernel and probability * kernel >= 1


def cycles():
    p = Q(2, 5)
    for n in range(3, 8):
        base = independent(n, p)
        eps = 1 / (4*sum(1/a for a in base))
        full = (1 << n)-1
        score = [(-1)**(n-s.bit_count())/a for s, a in enumerate(base)]
        mass = [a*(1+eps*h)**2 for a, h in zip(base, score)]
        mass[0] -= eps**2 * sum(a*h*h for a, h in zip(base, score))
        assert min(mass) > 0 and sum(mass) == 1
        paths = []
        for j in range(1, n):
            e = (1 << j)-1
            paths.extend((e, full ^ e))
            change = sum(a-b for s, (a, b) in enumerate(zip(mass, base))
                         if has(s, e) or has(s, full ^ e))
            assert change <= -eps
        def y(e, s):
            return Q(has(s, e)) / (1+eps*score[s])
        for e, f in product(paths, repeat=2):
            assert sum(a*y(e, s) for s, a in enumerate(mass)) == p**e.bit_count()
            joint = sum(a*y(e, s)*y(f, s) for s, a in enumerate(mass))
            assert joint == p**(e | f).bit_count()


def blocks():
    # Finite sample with positive, neighbor-dependent bridge acceptance.
    raw = [Q(1, 6), Q(1, 3), Q(1, 2)]
    good = [1, 2]
    values = range(len(raw))
    samples = []
    for b in product(good, repeat=3):
        block_mass = prod(raw[x] / sum(raw[j] for j in good) for x in b)
        allowed = [[j for j in values if j != (x+y) % 3] for x, y in zip(b, b[1:])]
        for g in product(*allowed):
            cond = prod(raw[x] / sum(raw[j] for j in support)
                        for x, support in zip(g, allowed))
            marks = frozenset(i for i, x in enumerate((b[0], g[0], b[1], g[1], b[2]))
                              if x == 1)
            samples.append((marks, block_mass*cond))
    assert sum(w for _, w in samples) == 1
    z = Q(7, 3)
    moment = sum(w*(1+z)**len(s) for s, w in samples)
    expansion = sum(z**k*sum(w for s, w in samples if set(t) <= s)
                    for k in range(6) for t in combinations(range(5), k))
    assert expansion == moment


if __name__ == "__main__":
    perturbation()
    explicit_constant()
    square_network()
    cycles()
    blocks()
    print("Star, signed mixture, cycle and contact identities passed.")
