"""Finite models of the annuli, split replacement and quotient operations."""

from fractions import Fraction
from itertools import combinations, product


def subsets(items):
    seq = tuple(items)
    for size in range(len(seq) + 1):
        for part in combinations(seq, size):
            yield frozenset(part)


def bands():
    for n in (1, 2, 3, 5):
        radii = [Fraction(1, 3 ** k) for k in range(4 * n + 1)]
        intervals = list(zip(radii[1:], radii))
        for x in radii + [(a + b) / 2 for a, b in intervals] + [Fraction(2)]:
            active = [k for k, (a, b) in enumerate(intervals) if a < x < b]
            assert len(active) <= 1
            if x in radii:
                assert not active
            possible = set(range(n)) - {k % n for k in active}
            assert bool(possible) == (n > 1 or not active)
            for owner in possible:
                assert all(not a < x < b for k, (a, b) in enumerate(intervals)
                           if k % n == owner)


def component(vertices, edges, x):
    if x not in vertices:
        return set()
    reached = {x}
    while True:
        step = {z for edge in edges if reached.intersection(edge)
                for z in edge if z in vertices}
        if step <= reached:
            return reached
        reached.update(step)


def splits(vertices, edges, p=0):
    """Use 0 for the root side, 1 for the opposite side and 2 for deletions."""
    rest = sorted(vertices - {p})
    for states in product(range(3), repeat=len(rest)):
        labels = dict(zip(rest, states))
        labels[p] = 0
        if any({labels[u], labels[v]} == {0, 1} for u, v in edges
               if u in vertices and v in vertices):
            continue
        sides = [{x for x in vertices if labels[x] == k} for k in range(3)]
        yield sides


def replacement():
    # Each graph has a closed cover in the sense that no edge skips the interface.
    universe = set(range(5))
    inner = {0, 1, 2, 3}
    strict = set()
    for front in (set(), {3}, {2, 3}):
        outer = (universe - inner) | front
        possible = [e for e in combinations(sorted(universe), 2)
                    if set(e) <= outer or set(e) <= inner]
        for edges in subsets(possible):
            kept = {}
            for left, right, gone in splits(inner, edges):
                if gone & front:
                    continue
                key = frozenset(left & front)
                for x in key:
                    assert component(front, edges, x) <= key
                if key not in kept or len(gone) < len(kept[key][2]):
                    kept[key] = left, right, gone
            target = set.intersection(*(s[0] for s in kept.values()))
            assert 0 in target
            for left, right, gone in splits(universe, edges):
                if gone & front:
                    continue
                a, b, cut = kept[frozenset(left & front)]
                assert b & front == right & front
                lnew = a | (left & outer)
                rnew = b | (right & outer)
                tnew = cut | (gone - inner)
                assert not (lnew & rnew or lnew & tnew or rnew & tnew)
                assert target <= lnew and rnew & outer == right & outer
                assert len(tnew) <= len(gone) and lnew | rnew | tnew == universe
                assert not any(set(e) & lnew and set(e) & rnew for e in edges)
                if len(tnew) < len(gone):
                    strict.add(len(front))
    assert strict == {0, 1, 2}


def contract(vertices, edges, window, blocks):
    assert window <= vertices
    names = {x: x for x in window}
    used = set()
    for j, block in enumerate(blocks):
        assert block & window and block <= vertices and not block & used
        assert component(block, edges, next(iter(block))) == block
        used.update(block)
        for x in block & window:
            names[x] = ("block", j)
    image = {(names[x], names[y]) for x, y in edges
             if x in window and y in window and names[x] != names[y]}
    return set(names.values()), image, names


def rank(vertices, edges, labels, n):
    for size in range(n):
        for cut in combinations(vertices - {0}, size):
            if not component(vertices - set(cut), edges, 0) & labels:
                return False
    return True


def quotients():
    # An outer excursion returns through a different point of the retained region.
    for n in (1, 2, 3):
        rails = [list(range(1 + 8 * i, 9 + 8 * i)) for i in range(n)]
        universe = set(range(8 * n + 1))
        edges = {(u, v) for rail in rails for u, v in zip(rail, rail[1:] + [0])}
        window = universe.copy()
        blocks = []
        for rail in rails:
            window -= {rail[0], rail[4]}
            blocks.extend([set(rail[:2]), set(rail[3:6])])
        options = [(x[6], y[6]) for x, y in combinations(rails, 2)]
        for ties in subsets(options):
            g = edges | ties
            for block in blocks[1::2]:
                fiber = block & window
                assert component(fiber, g, next(iter(fiber))) != fiber
            nodes, links, names = contract(universe, g, window, blocks)
            labels = {names[r[1]] for r in rails}
            assert not rank(window, g, {r[1] for r in rails}, n)
            assert rank(nodes, links, labels, n)
            assert not rank(nodes, links, labels, n + 1)
            for r in rails:
                lane = {names[z] for z in r if z in window}
                assert component(lane, links, names[r[1]]) == lane
                lifted = {z for z in window if names[z] in lane}
                for block in blocks:
                    if lifted & block:
                        lifted |= block
                assert lifted == set(r) and component(lifted, g, r[0]) == lifted


if __name__ == "__main__":
    bands()
    replacement()
    quotients()
    print("Annuli, replacement cuts and lifted quotient connections verified.")
