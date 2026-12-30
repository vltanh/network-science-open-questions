"""Small cover tests, finite quotients and paired constructions over rationals."""

from collections import Counter
from itertools import combinations, product
from walks import Q, Walks, add, evaluate


def assert_classes():
    figure = [(v, i) for i, e in enumerate([(1, 2), (1, 4), (2, 3), (2, 4), (3, 4)])
              for v in e]
    base, tree = Walks(figure, True), Walks(figure)
    for w in (base, tree):
        w.check()
        assert {(a, b) for a in (0, 2, 3) for b in (0, 2)
                if w.character(a, b, None if w.finite else 5)} == {(0, 0), (0, 2)}
    assert base.polynomial([0, 2], [0, 2]) == (-Q(1, 2), 1)
    assert base.polynomial([0, 3], [0, 2]) == (-Q(1, 3), 1)
    assert base.polynomial([2, 3], [0, 2]) == (1,)
    assert tree.polynomial([0, 2], [0, 2], 2) == (-Q(1, 2), 1)
    assert tree.polynomial([0, 3], [0, 2], 2) == (Q(2, 9), -1, 1)
    # Relations from every truncation have to vanish at the parameter.
    g = tree.polynomial([2, 3], [0, 2], 2)
    h = tree.polynomial([2, 3], [0, 2], 3)
    assert h == (-Q(1, 2), 1) and g and evaluate(g, Q(1, 2)) != 0
    print("Figure 8, normalized parameters on the cover: 1/2, 1/3 and 2/3.")

    for edges in ([(0, 0)]*2, list(product(range(2), repeat=2))):
        tree = Walks(edges)
        tree.check()
        assert tree.polynomial([0, 2], [0, 2], 3) == ()
        assert Walks(edges, True).polynomial([0, 2], [0, 2]) in [(-1, 1), (0, -1, 1)]
    attached = list(product(range(2), repeat=2)) + [(i, i+2) for i in range(2)] \
        + [(i+2, i) for i in range(2)]
    assert Walks(attached).polynomial([0, 3], [0, 3], 1) == (1,)
    for n in range(1, 6):
        path = [(i//2, (i+1)//2) for i in range(n)]
        w, t = Walks(path, True), Walks(path)
        w.check()
        t.check()
        a, b = [sorted(x for j, x in w.symbols if j == i) for i in (0, 1)]
        for left, right in product(combinations(a, 2), combinations(b, 2)):
            assert w.polynomial(left, right) == t.polynomial(left, right, n*n+1)
    print("Parallel edges, cycles, attached leaves and tree boundaries passed.")


def twins(d, size, core):
    """The core vertex labels on each side run from 0 through size-1."""
    edges = [((j, x), (j, y)) for j in (1, -1) for x, y in core]
    hub = (2, 0)
    for s in (0, 1):
        counts = Counter(edge[s] for edge in core)
        num = 0
        for x in range(size):
            for _ in range(d-counts[x]):
                dummy = (0, num)
                num += 1
                for u in [(1, x), (-1, x), hub]:
                    edges.append((u, dummy) if s == 0 else (dummy, u))
        assert num+1 > d
    edges.append((hub, hub))
    assert len(set(edges)) == len(edges)
    return Walks(edges, True)


def twisted(w, s, a, v, z):
    """On a right star conjugate the equal-weight projection by the edge weights."""
    out = {}
    for (j, _), x in v.items():
        block = w.stars[s, w.edges[j][s]]
        if len(block) != a:
            continue
        for i in block:
            factor = z[i]/z[j] if s == 1 else 1
            add(out, x * factor / a, {(i, ()): Q(1)})
    return out


def certify(w, d, values, c, z):
    """Check the eigenvalue, both forbidden projections and the cyclic span."""
    v = {(i, ()): Q(sign*values[u])
         for i, ((sign, u), _) in enumerate(w.edges)
         if sign in (-1, 1) and u in values and values[u]}
    assert v and c not in (0, 1)
    assert twisted(w, 0, d, v, z) == v
    u = twisted(w, 1, d, v, z)
    assert twisted(w, 1, d, u, z) == u
    assert twisted(w, 0, d, u, z) == {i: c*y for i, y in v.items()}
    for s, a in w.symbols:
        if a not in (0, d):
            assert not twisted(w, s, a, v, z)
            assert not twisted(w, s, a, u, z)


def degree_data(w):
    return [Counter(len(star) for (i, _), star in w.stars.items() if i == s)
            for s in (0, 1)]


def same_degrees():
    d, size = 4, 18
    expected = None
    for mask in range(1, 8):
        sizes = [k for k in range(1, d) if mask & (1 << (k-1))]
        lengths = sizes + [sizes[0]] * (3-len(sizes))
        lengths = [k for k in lengths for _ in range(6//k)]
        core = [(u, j) for j, u in enumerate(i for i, k in enumerate(lengths)
                                              for _ in range(k))]
        assert len(core) == size
        w = twins(d, size, core)
        expected = expected or degree_data(w)
        assert degree_data(w) == expected
        for k in sizes:
            certify(w, d, {lengths.index(k): 1}, Q(k, d*d), [Q(1)]*len(w.edges))

    cycle = list(product(range(2), repeat=2)) + [(i, i) for i in range(2, size-2)]
    w = twins(d, size, cycle)
    assert degree_data(w) == expected
    for r in (Q(1), Q(2), Q(3), Q(7), Q(-2), Q(-11)):
        z = [r*r if x[0] in (-1, 1) and x[0] == y[0] and x[1] == y[1] == 0
             else Q(1) for x, y in w.edges]
        c = (2+r+1/r)/(d*d)
        certify(w, d, {0: r, 1: 1}, c, z)
    print("Matched degree sequences, signed star vectors and cycle twists passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert_classes()
    same_degrees()
