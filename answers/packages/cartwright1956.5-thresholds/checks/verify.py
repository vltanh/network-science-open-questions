"""Independent exact computations of the threshold gap, its witnesses and its forest formula."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import prod

from thresholds import Certificate, Layer, certify, verify


def minimal(masks):
    """The inclusion-minimal masks in this family."""
    return {s for s in masks if not any(t != s and not t & ~s for t in masks)}


def restriction_test(m, missed):
    """Calculate the repair ratios directly, without forest or exchange arguments."""
    full = (1 << m) - 1
    deficits, largest = [], []
    unit_max = 1
    witness = None
    for support in range(1 << m):
        repairs = minimal({s & support for s in missed})
        delta = min(s.bit_count() for s in repairs)
        repair = max(repairs, key=int.bit_count)
        deficits.append(delta)
        largest.append(repair.bit_count())
        if delta == 1 and repair.bit_count() >= unit_max:
            witness = support, repair
            unit_max = repair.bit_count()

    assert all(M <= unit_max * d for M, d in zip(largest, deficits))
    if witness:
        support, repair = witness
        high = support ^ repair
        assert deficits[high] == 0
        for r in [1, Fraction(unit_max + 1, 2), unit_max]:
            best = min((s & repair).bit_count() + r * (s & high).bit_count() for s in missed)
            assert best == r
    if deficits[full] and largest[full] == unit_max * deficits[full]:
        for d in minimal(missed):
            if d.bit_count() == largest[full]:
                assert min((s & d).bit_count() + unit_max * (s & ~d).bit_count()
                           for s in missed) == largest[full]
    return unit_max, deficits


def each_family():
    # Encode all feasible subsets as the unions of the downward closures of choices.
    m = 4
    for bits in range(1, 1 << (1 << m), 2):
        feasible = {s for s in range(1 << m) if bits >> s & 1}
        if all(s ^ (1 << i) in feasible for s in feasible for i in range(m) if s >> i & 1):
            rejected = {(1 << m) - 1 - s for s in feasible}
            restriction_test(m, rejected)


def spanning_forests(n, pairs):
    """Grow partitions by edges. Joining a previously joined pair would make a cycle."""
    def grow(i, components, mask):
        if i == len(pairs):
            if all(components[u] == components[v] for u, v in pairs):
                yield mask
            return
        yield from grow(i + 1, components, mask)
        u, v = pairs[i]
        a, b = components[u], components[v]
        if a != b:
            joined = tuple(a if j == b else j for j in components)
            yield from grow(i + 1, joined, mask | (1 << i))
    return tuple(grow(0, tuple(range(n)), 0))


def forest_load(forests, missed):
    load = 1
    for t in forests:
        bad, = [s for s in missed if not s & t]
        for s in missed:
            if (s & t).bit_count() == 1:
                load = max(load, (bad & ~s).bit_count())
    return load


def signed_masks(n, edges):
    return {sum((x[u] * x[v] != sign) << i for i, (u, v, sign) in enumerate(edges))
            for x in product((-1, 1), repeat=n)}


def compare(n, edges, weights, missed, deficit, factor):
    c = certify(n, edges, weights)
    lo, hi = verify(n, edges, weights, c)
    best = min(sum(w for i, w in enumerate(weights) if s >> i & 1) for s in missed)
    area = prev = 0
    for t in sorted(set(weights) - {0}):
        support = sum((w >= t) << i for i, w in enumerate(weights))
        area += (t - prev) * deficit[support]
        prev = t
    local = 1
    for t, packing in c.layers:
        failures = {i for i, (u, v, sign) in enumerate(edges)
                    if weights[i] >= t and c.labels[u] * c.labels[v] != sign}
        assert {block[0] for block in packing} == failures
        loads = Counter(j for block in packing for j in block)
        for block, price in packing.items():
            assert price == Fraction(1, max(loads[j] for j in block))
        local = max(local, max(loads.values(), default=0))
    assert lo <= area <= best <= hi <= local * lo <= factor * lo
    assert local <= factor
    return area, best


def signed_networks():
    n = 4
    pairs = list(combinations(range(n), 2))
    forests = spanning_forests(n, pairs)
    # A vertex switch can make all edges at vertex 0 positive.
    for signs in product((-1, 1), repeat=3):
        edges = [(u, v, s) for (u, v), s in zip(pairs, (1, 1, 1) + signs)]
        missed = signed_masks(n, edges)
        k, delta = restriction_test(len(edges), missed)
        assert k == forest_load(forests, missed)
        circuits = minimal({s for s, d in enumerate(delta) if d})
        assert (k == 1) == all(not a & b for a, b in combinations(circuits, 2))
        actual = Fraction(1)
        for w in product(range(4), repeat=len(edges)):
            area, best = compare(n, edges, w, missed, delta, k)
            if area:
                actual = max(actual, Fraction(best, area))
        assert k == actual

    # Loops, parallel ties, a disconnected component, a fractional calibration and an isolate.
    edges = [(0, 1, 1), (0, 1, -1), (0, 0, -1), (2, 3, 1), (2, 3, -1)]
    missed = signed_masks(5, edges)
    k, delta = restriction_test(len(edges), missed)
    assert k == 1
    assert compare(5, edges, [1, 3, Fraction(3, 5), 2, 1], missed, delta, k) == (Fraction(13, 5),) * 2
    assert verify(0, [], [], certify(0, [], [])) == (0, 0)
    absent = [(0, 1, -1)]
    assert verify(2, absent, [0], certify(2, absent, [0])) == (0, 0)


def noncommuting():
    # Composition in S3. A common left translation fixes the root label.
    group = list(permutations(range(3)))
    def compose(a, b):
        return tuple(a[i] for i in b)
    pairs = [(0, 1), (1, 2), (2, 0), (0, 2), (1, 2)]
    forests = spanning_forests(3, pairs)
    for g in product(group, repeat=3):
        gains = [group[2], group[1], *g]
        missed = set()
        for rest in product(group, repeat=2):
            x = [group[0], *rest]
            missed.add(sum((compose(x[u], s) != x[v]) << i
                           for i, ((u, v), s) in enumerate(zip(pairs, gains))))
        k, _ = restriction_test(len(pairs), missed)
        assert k == forest_load(forests, missed)


def separation():
    # The common edge belongs to both negative triangles. The last component
    # contributes its smallest weight to both costs, forcing strict inequality at k.
    edges = [(0, 1, -1), (0, 2, 1), (1, 2, 1), (0, 3, 1), (1, 3, 1),
             (4, 5, -1), (5, 6, 1), (4, 6, 1)]
    missed = signed_masks(7, edges)
    k, delta = restriction_test(len(edges), missed)
    assert k == 2 and delta[-1] == 2
    assert max(s.bit_count() for s in minimal(missed)) == 3
    for r in (2, 3, 6, 15):
        w = [r] + [Fraction(r, 2)] * 4 + [1] * 3
        assert compare(7, edges, w, missed, delta, k) == (1 + Fraction(r, 2), 1 + r)

    # A faulty certificate must be rejected even when its numerical value is plausible.
    for packing in [{(0, 1, 2): 2}, {(0,): 1}, {(1, 2, 3, 4): 1},
                    {(0, 0): 1}, {(0, 1, 2): -1}]:
        bad = Certificate((1,) * 7, (Layer(Fraction(1), packing),))
        try:
            verify(7, edges, [1] * len(edges), bad)
        except ValueError:
            continue
        raise AssertionError("invalid packing accepted")


if __name__ == "__main__":
    each_family()
    signed_networks()
    noncommuting()
    separation()
    print("Restriction ratios, spanning forests, signed cycles and bounds agree.")
