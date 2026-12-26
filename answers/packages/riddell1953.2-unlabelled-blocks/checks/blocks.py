"""Exact finite checks for the graph counts, kernel formulas and analytic bounds."""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations, product
from math import comb, factorial, lcm, prod


def bits(mask):
    """Indices of set bits in increasing order."""
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


@cache
def pairs(n):
    return tuple(combinations(range(n), 2))


def edge_action(p):
    """Action on pairs in lexicographic order."""
    edges = pairs(len(p))
    index = {e: i for i, e in enumerate(edges)}
    return tuple(index[tuple(sorted((p[u], p[v])))] for u, v in edges)


def cycles(p):
    missing = set(range(len(p)))
    out = []
    while missing:
        i = min(missing)
        orbit = []
        while i in missing:
            missing.remove(i)
            orbit.append(i)
            i = p[i]
        assert i == orbit[0]
        out.append(tuple(orbit))
    return tuple(out)


def connected(n, edges, survivors):
    seed = survivors & -survivors
    assert seed
    seen = seed
    while True:
        before = seen
        for u, v in edges:
            pair = (1 << u) | (1 << v)
            if pair & seen:
                seen |= pair & survivors
        if seen == before:
            return seen == survivors


def connectivity(n, edges):
    full = (1 << n) - 1
    for r in range(n - 1):
        for deleted in combinations(range(n), r):
            alive = full ^ sum(1 << i for i in deleted)
            if not connected(n, edges, alive):
                return r
    return n - 1


def by_relabelling(n):
    """Enumerate all isomorphism classes and retain the labelled multiplicities."""
    actions = [tuple(1 << i for i in edge_action(p)) for p in permutations(range(n))]
    found = bytearray(1 << len(pairs(n)))
    unlabelled, labelled = Counter(), Counter()
    for mask in range(len(found)):
        if found[mask]:
            continue
        indices = tuple(bits(mask))
        orbit = {sum(p[i] for i in indices) for p in actions}
        assert mask == min(orbit) and len(actions) % len(orbit) == 0
        for copy in orbit:
            found[copy] = 1
        k = connectivity(n, tuple(pairs(n)[i] for i in indices))
        for r in range(k + 1):
            unlabelled[r, len(indices)] += 1
            labelled[r, len(indices)] += len(orbit)
    assert all(found)
    for m in range(len(pairs(n)) + 1):
        assert labelled[0, m] == comb(len(pairs(n)), m)
    return unlabelled, labelled


def cut_weights(n, r):
    """Combine cut subfamilies with the same forbidden edge set."""
    full = (1 << n) - 1
    cuts = set()
    for a in range(1, full):
        b = full ^ a
        while b:
            if n - (a | b).bit_count() < r:
                missing = 0
                for k, (i, j) in enumerate(pairs(n)):
                    if ((a >> i) & (b >> j) | (a >> j) & (b >> i)) & 1:
                        missing |= 1 << k
                cuts.add(missing)
            b = (b - 1) & (full ^ a)
    signed = {0: 1}
    for cut in sorted(cuts):
        new = Counter(signed)
        for mask, w in signed.items():
            new[mask | cut] -= w
        signed = {mask: w for mask, w in new.items() if w}
    return signed


@cache
def cycle_poly(lengths):
    coeff = [1]
    for h in lengths:
        coeff.extend([0] * h)
        for j in range(len(coeff) - 1, h - 1, -1):
            coeff[j] += coeff[j - h]
    return tuple(coeff)


def by_cuts(n, r, representatives):
    out = Counter()
    weights = cut_weights(n, r)
    for p, multiplicity in representatives:
        masks = [sum(1 << i for i in c) for c in cycles(edge_action(p))]
        for ban, w in weights.items():
            allowed = tuple(sorted(x.bit_count() for x in masks if not x & ban))
            for m, c in enumerate(cycle_poly(allowed)):
                out[m] += w * multiplicity * c
    assert all(v % factorial(n) == 0 for v in out.values())
    return Counter({m: v // factorial(n) for m, v in out.items()})


def check_tilt(p):
    n = len(p)
    moved = {i for i, j in enumerate(p) if i != j}
    h = len(moved)
    N = comb(n - h, 2)
    orbits = cycles(edge_action(p))
    external = [c for c in orbits if not moved.isdisjoint(pairs(n)[c[0]])]
    assert sum(map(len, external)) == len(pairs(n)) - N
    assert 2 * sum(len(c) == 1 for c in external) <= h
    if not moved or not N:
        return
    fixed = Counter()
    for mask in range(1 << len(orbits)):
        chosen = [pairs(n)[i] for j in bits(mask) for i in orbits[j]]
        degree = Counter(v for e in chosen for v in e)
        for r in range(min(degree[i] for i in moved) + 1):
            fixed[len(chosen), r] += 1
    for m in range(N):
        for theta in (Q(1), Q(3, 2), Q(2)):
            u = Q(m, N - m) * theta**2
            if u > 1:
                continue
            rhs = comb(N, m) * prod(1 + u ** len(c) for c in external)
            for r in range(n):
                assert fixed[m, r] * theta ** (r * h) <= rhs


def simple_checks():
    by_order = {}
    for n in range(2, 8):
        by_order[n] = by_relabelling(n)
        U, A = by_order[n]
        if n <= 6:
            types, multiplicity = {}, Counter()
            for p in permutations(range(n)):
                key = tuple(sorted(map(len, cycles(p))))
                types[key] = p
                multiplicity[key] += 1
            reps = [(p, multiplicity[k]) for k, p in types.items()]
            for p, _ in reps:
                check_tilt(p)
            for r in range(1, n):
                got = by_cuts(n, r, reps)
                for m in range(len(pairs(n)) + 1):
                    assert U[r, m] == got[m], (n, r, m, U[r, m], got[m])
        if n >= 3:
            assert U[2, n] == 1 and A[2, n] * (2 * n) == factorial(n)
        print("Order", n, "unlabelled blocks by size from n",
              [U[2, m] for m in range(n, len(pairs(n)) + 1)])
    return by_order


def degree_vectors(v, total, lower=3):
    if v == 0:
        if total == 0:
            yield ()
        return
    for first in range(lower, total // v + 1):
        for tail in degree_vectors(v - 1, total - first, first):
            yield (first,) + tail


def rows(degrees):
    """Lexicographic edge multiplicities for a prescribed degree vector."""
    if not degrees:
        yield ()
        return
    if 2 * max(degrees) > sum(degrees):
        return
    for first in product(*(range(min(d, degrees[0]) + 1) for d in degrees[1:])):
        if sum(first) != degrees[0]:
            continue
        for tail in rows(tuple(d - x for d, x in zip(degrees[1:], first))):
            yield first + tail


def kernels(j):
    for v in range(2, 2 * j + 1):
        for degrees in degree_vectors(v, 2 * (v + j)):
            if max(degrees) > v + j:
                continue
            perms = [edge_action(p) for p in permutations(range(v))
                     if all(degrees[i] == degrees[p[i]] for i in range(v))]
            seen = set()
            for multiplicity in rows(degrees):
                if multiplicity in seen:
                    continue
                orbit, aut = set(), []
                for p in perms:
                    m = tuple(multiplicity[i] for i in p)
                    orbit.add(m)
                    if m == multiplicity:
                        aut.append(p)
                assert len(orbit) * len(aut) == len(perms)
                seen.update(orbit)
                simple = [e for e, c in zip(pairs(v), multiplicity) if c]
                if v > 2 and connectivity(v, simple) < 2:
                    continue
                yield v, multiplicity, aut


def edge_permutations(multiplicity, aut):
    classes, start = [], 0
    for count in multiplicity:
        classes.append(tuple(range(start, start + count)))
        start += count
    for p in aut:
        for blocks in product(*(permutations(classes[i]) for i in p)):
            yield tuple(i for block in blocks for i in block)


def check_components(v, edge_classes, action):
    """Test the orbit-deficit argument on the entire edge action."""
    moved = {i for i, j in enumerate(action) if i != j}
    if not moved or v < 5:
        return
    ends = [set(pairs(v)[i]) for i in edge_classes]
    adjacent = [{j for j, f in enumerate(ends) if f & e} for e in ends]
    components = []
    rest = moved.copy()
    while rest:
        root = rest.pop()
        stack, comp = [root], {root}
        while stack:
            i = stack.pop()
            new = {j for j in rest if adjacent[i] & adjacent[j]}
            stack.extend(new)
            comp.update(new)
            rest -= new
        assert {action[i] for i in comp} == comp
        components.append(comp)
    b = len(action) - len(cycles(action))
    assert 2 * len(components) <= len(moved) <= 2 * b
    if b == len(components):
        assert all(edge_classes[action[i]] == edge_classes[i] for i in moved)


def chain_terms(edge_classes, action):
    """Expand admissible zero sets and record the positive cycle lengths."""
    orbits = cycles(action)

    def expand(i, reserved, lengths):
        if i == len(orbits):
            yield tuple(sorted(lengths))
            return
        c = orbits[i]
        yield from expand(i + 1, reserved, lengths + (len(c),))
        touched = {edge_classes[e] for e in c}
        if len(touched) == len(c) and not touched & reserved:
            yield from expand(i + 1, reserved | touched, lengths)

    return Counter(expand(0, set(), ()))


@cache
def coefficient(lengths, t):
    """Coefficient of the product of z^h/(1-z^h) over positive orbits."""
    if not lengths:
        return int(t == 0)
    t -= sum(lengths)
    if t < 0:
        return 0
    if lengths[-1] == 1:
        return comb(t + len(lengths) - 1, len(lengths) - 1)
    a = [1] + [0] * t
    for h in lengths:
        for k in range(h, t + 1):
            a[k] += a[k-h]
    return a[t]


def formulas(j):
    ordinary, labelled = Counter(), Counter()
    cubic, swaps = Q(0), Q(0)
    for v, mult, aut in kernels(j):
        classes = tuple(i for i, x in enumerate(mult) for _ in range(x))
        group = list(edge_permutations(mult, aut))
        H = len(group)
        identity = tuple(range(len(classes)))
        assert H == len(aut) * prod(factorial(a) for a in mult)
        assert group.count(identity) == (2 if v == 2 else 1)
        P = sum(comb(c, 2) for c in mult)
        T = sum(len(cycles(p)) == len(p) - 1 for p in group)
        if v >= 5:
            assert T == P
        if v == 2 * j:
            cubic += Q(1, H)
            swaps += Q(T, H)
        for p in group:
            check_components(v, classes, p)
            for lengths, c in chain_terms(classes, p).items():
                ordinary[v, lengths] += Q(c, H)
        for lengths, c in chain_terms(classes, identity).items():
            labelled[v, lengths] += Q(c, H)
    return ordinary, labelled, Q(3*j - 1, 2) * swaps / cubic


def evaluate(formula, n):
    return sum((w * coefficient(lengths, n - v)
                for (v, lengths), w in formula.items() if v <= n), Q(0))


def kernel_checks(by_order):
    for j in (1, 2, 3):
        ordinary, labelled, c = formulas(j)
        for n, (U, A) in by_order.items():
            assert evaluate(ordinary, n) == U[2, n+j], (n, j)
            assert evaluate(labelled, n) * factorial(n) == A[2, n+j]
        period = lcm(*range(1, 3*j + 1))
        if j <= 2:
            for start in range(6*j, 6*j + period):
                seq = [evaluate(ordinary, start + k*period) for k in range(3*j+1)]
                for _ in range(3*j - 1):
                    seq = [b - a for a, b in zip(seq, seq[1:])]
                assert seq[0] == seq[1] > 0
        n = 50_000
        ratio = evaluate(ordinary, n) / evaluate(labelled, n)
        if j == 1:
            assert abs(ratio - 2) < Q(1, 1000)
            print("Excess one, ratio", float(ratio))
        else:
            if j == 2:
                assert c == Q(9, 2)
            assert c > 0 and abs(n * (ratio - 1) - c) < Q(1, 100)
            print("Excess", j, "correction", c, "scaled finite value", float(n * (ratio - 1)))


def exp_bounds(x):
    """Rational enclosure by the positive series and a geometric tail."""
    assert 0 <= x <= 3
    d = 24
    a = sum(x**i / factorial(i) for i in range(d))
    return a, a + x**d / factorial(d) / (1 - x / (d + 1))


def log_bounds(x):
    """Rational enclosure by the odd series at (x-1)/(x+1)."""
    y = (x-1) / (x+1)
    d = 18
    a = sum(2 * y**(2*i+1) / (2*i+1) for i in range(d))
    e = 2 * abs(y)**(2*d+1) / ((2*d+1) * (1-y*y))
    return a-e, a+e


def numerical_gaps():
    """Constants in the uniform low-degree upper bound for connected graphs."""
    def lo(x):
        return exp_bounds(Q(x))[0]

    x = Q("0.3")
    assert x * exp_bounds(1 + x*x / (1-x))[1] < 1
    assert Q(10, 3) < lo(2) / 2
    for s, bound in [(Q("0.22"), "0.37"), (Q("0.30"), "0.417")]:
        t = Q(bound)
        assert t*t < (1-t)*s
        assert 1 + log_bounds(t)[0] > (0 if s < Q("0.30") else Q("0.12"))
    s, t = Q("0.45"), Q("0.48")
    upper = (-s - (1-s)*log_bounds(1-s)[0] - 2*s*(1-s/2) + s*log_bounds(Q(2))[1]
             - log_bounds(1-t)[0] - t - s*log_bounds(t)[0])
    assert upper < -Q("0.002")
    u = Q("0.303")
    assert 2 / lo("1.89") < u
    assert (2 / Q("0.78"))**2 / lo("2.22") * (Q(1, 2) + u/(3*(1-u))) < Q("0.462")
    for a, b, floor in (("0", "0.35", "0.478"), ("0.35", "0.40", "0.445"),
                        ("0.40", "0.45", "0.399")):
        for s in (Q(a), Q(b)):
            assert (1-3*s/2)*lo(2*s)/2 > Q(floor)
        ceiling = Q("0.462") - Q("0.12") * lo(2) * max(0, Q(a)-Q("0.30"))
        assert ceiling < Q(floor) - Q("0.01")
    print("Rational bounds for the low-degree estimates passed.")



def transform(mask, p):
    return sum(1 << p[i] for i in bits(mask))


def marked_checks(n):
    """Construct degree-h extensions of marked graphs up to isomorphism."""
    v = n - 1
    parent_actions = [(p, edge_action(p)) for p in permutations(range(v))]
    actions = [edge_action(p) for p in permutations(range(n))]
    seen, attached, exclusive = set(), set(), set()
    marked = Counter()
    for mask in range(1 << len(pairs(v))):
        if mask in seen:
            continue
        aut = []
        for p, action in parent_actions:
            other = transform(mask, action)
            seen.add(other)
            if other == mask:
                aut.append(p)
        edges = tuple(pairs(v)[i] for i in bits(mask))
        k = connectivity(v, edges)
        for subset in range(1 << v):
            h = subset.bit_count()
            if h == v or any(transform(subset, p) < subset for p in aut):
                continue
            marked[h, mask.bit_count()] += 1
            new = edges + tuple((i, v) for i in bits(subset))
            extension = sum(1 << pairs(n).index(e) for e in new)
            orbit = {transform(extension, act) for act in actions}
            attached.update((h, x) for x in orbit)
            if k >= h + 1:
                assert connectivity(n, new) == h
                assert exclusive.isdisjoint(orbit)
                exclusive.update(orbit)
    for h in range(v):
        for m in range(len(pairs(v)) + 1):
            assert marked[h, m] * factorial(h) * factorial(v-h) >= comb(len(pairs(v)), m)
    for mask in range(1 << len(pairs(n))):
        edges = tuple(pairs(n)[i] for i in bits(mask))
        deg = Counter(x for e in edges for x in e)
        h = min(deg[i] for i in range(n))
        if h < v:
            assert (h, mask) in attached


if __name__ == "__main__":
    numerical_gaps()
    kernel_checks(simple_checks())
    for order in range(3, 7):
        marked_checks(order)
    print("Degree extensions of marked parents passed.")
