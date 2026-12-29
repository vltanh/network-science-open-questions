"""Exact local and finite graph tests of the intersection gap."""
from fractions import Fraction as F
from itertools import product


def law(d, r, s):
    def atom(k):
        return r**k * (1-r)**(d-k) - s*(-1)**k
    weights = [atom(m.bit_count()) for m in range(1 << d)]
    assert min(weights) > 0 and sum(weights) == 1
    return weights


def forced(weights, bits):
    return sum(w for m, w in enumerate(weights) if m & bits == bits)


def stars():
    for d in range(3, 8):
        p = F(2, 5)
        s = p**d / 2
        weights = law(d, p, s)
        for bits in range(1 << d):
            prob = forced(weights, bits)
            if bits < (1 << d)-1:
                assert prob == p**bits.bit_count()
            elif d == 4:
                assert prob == p**d - s
            elif d == 3:
                assert prob > p**d
        for colors in product(range(3), repeat=d):
            a, b = colors.count(1), colors.count(2)
            if not a or not b:
                continue
            red = sum(1 << j for j in range(d) if colors[j] == 1)
            blue = sum(1 << j for j in range(d) if colors[j] == 2)
            prob = sum(w for m, w in enumerate(weights) if m & red and m & blue)
            assert prob == (1-(1-p)**a)*(1-(1-p)**b) - s*(a+b == d)


def routes():
    # Opposite terminals 4,5 on an octahedron. Interior vertices form a cycle.
    # Port bits 1,2 face the source and sink. Bits 4,8 face next and previous.
    for first in range(4):
        for length in range(4):
            for sign in ((1, -1) if length else (1,)):
                walk = [(first + sign*i) % 4 for i in range(length+1)]
                bits = [0]*4
                bits[walk[0]] |= 1
                bits[walk[-1]] |= 2
                for a, b in zip(walk, walk[1:]):
                    bits[a] |= 4 if sign == 1 else 8
                    bits[b] |= 8 if sign == 1 else 4
                vertices = [4, *walk, 5]
                edges = {tuple(sorted(e)) for e in zip(vertices, vertices[1:])}
                assert sum(m.bit_count() for m in bits) == 2*len(edges)-2
                yield bits, edges


def connects(cfg):
    reached = {i for i, m in enumerate(cfg) if m & 1}
    for _ in range(3):
        for i, m in enumerate(cfg):
            j = (i+1) % 4
            if m & 4 and cfg[j] & 8 and (i in reached or j in reached):
                reached.update((i, j))
    return any(cfg[i] & 2 for i in reached)


def octahedron():
    h = F(1, 4)
    s = h**4 / 2
    # Each switch leaves at most three random exterior stars.
    delta = s**4 / 8
    r, t = F(1, 2)-delta, F(1, 2)+delta
    ref, alt = law(4, r, 0), law(4, t, s)
    den = (8*s.denominator**4)**4
    def numerators(weights):
        ints = [int(x*den) for x in weights]
        assert sum(ints) == den
        return ints
    before, after = numerators(ref), numerators(alt)
    probs = [0]*5
    paths = list(routes())
    for cfg in product(range(16), repeat=4):
        crossing = connects(cfg)
        assert crossing == any(
            all(cfg[j] & bits[j] == bits[j] for j in range(4)) for bits, _ in paths
        )
        if crossing:
            mass = 1
            for m in cfg:
                mass *= before[m]
            probs[0] += mass
            for j, m in enumerate(cfg):
                mass = mass // before[m] * after[m]
                probs[j+1] += mass
    assert all(x > y for x, y in zip(probs, probs[1:]))
    prob = [F(x, den**4) for x in probs]
    q, T = r**2, t**2
    # Exact independent bond reliability, with no terminal conditioning.
    edges = sorted(set().union(*(path for _, path in paths)))
    masks = [sum(1 << edges.index(e) for e in path) for _, path in paths]
    pi = sum(q**cfg.bit_count() * (1-q)**(len(edges)-cfg.bit_count())
             for cfg in range(1 << len(edges))
             if any(cfg & mask == mask for mask in masks))
    assert q*prob[0] <= pi
    open_probs = [forced(alt, i) for i in range(16)]
    def joint(bits):
        v = F(1)
        for m in bits:
            v *= open_probs[m]
        return v
    energy = second = F(0)
    for a, path in paths:
        x = joint(a)
        assert x == T**(len(path)-1)
        for b, other in paths:
            ratio = joint([i | j for i, j in zip(a, b)]) / (x*joint(b))
            bound = T**(-len(path & other))
            assert ratio <= bound
            energy += bound / len(paths)**2
            second += ratio / len(paths)**2
    assert 1 <= prob[-1]*second <= prob[0]*energy <= pi*energy/q


if __name__ == "__main__":
    stars()
    octahedron()
    print("Star, boundary, switch, path pair and energy checks passed.")
