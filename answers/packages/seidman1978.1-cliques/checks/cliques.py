"""Clique tuples from the complement graph. Python integers encode vertex sets."""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb


def graph(n, edges):
    h = [0] * n
    for x, y in edges:
        h[x] |= 1 << y
        h[y] |= 1 << x
    return h


def masks(n):
    return range(1 << n)


def all_graphs(n):
    pairs = list(combinations(range(n), 2))
    for code in masks(len(pairs)):
        yield graph(n, (e for i, e in enumerate(pairs) if code >> i & 1))


def sweep(h, r, order=None, labelled=False):
    """Count ordered tuples by nonempty membership masks or by exact labelled rows."""
    n = len(h)
    order = list(range(n) if order is None else order)
    if sorted(order) != list(range(n)):
        raise ValueError("The order must be a permutation.")
    # For each row, store selected and waiting vertices. The rest are covered.
    initial = ((0, 0),) * r
    zero = (0,) * (r if labelled else (1 << r) - 1)
    rows = {initial: Counter({zero: 1})}
    seen = 0
    for x in order:
        bit = 1 << x
        seen |= bit
        keep = sum(1 << y for y in range(n) if seen >> y & 1 and h[y] & ~seen)
        target = defaultdict(Counter)
        for state, weights in rows.items():
            for choices in masks(r):
                nxt = []
                for i, (selected, waiting) in enumerate(state):
                    if choices >> i & 1:
                        if selected & h[x]:
                            break
                        selected |= bit
                        waiting &= ~h[x]
                    elif not selected & h[x]:
                        waiting |= bit
                    if waiting & ~keep:
                        break
                    nxt.append((selected & keep, waiting))
                else:
                    out = target[tuple(nxt)]
                    for key, value in weights.items():
                        data = list(key)
                        if labelled:
                            for i in range(r):
                                if choices >> i & 1:
                                    data[i] |= bit
                        elif choices:
                            data[choices - 1] += 1
                        out[tuple(data)] += value
        rows = target
    return rows[initial]


def cut_test(h, seen, r):
    """Enumerate the rectangles directly, allowing multiplicities to detect overlaps."""
    n = len(h)
    side = [x for x in range(n) if seen >> x & 1]
    other = [x for x in range(n) if not seen >> x & 1]
    boundary = sum(1 << x for x in side if h[x] & ~seen)
    left = []
    for a in masks(n):
        if a & ~seen or any(h[x] & a for x in side if a >> x & 1):
            continue
        waiting = sum(1 << x for x in side if not (a >> x & 1 or h[x] & a))
        if not waiting & ~boundary:
            left.append((a, a & boundary, waiting))
    right = [b for b in masks(n) if not b & seen]
    inputs = Counter()
    for rows in product(left, repeat=r):
        options = []
        for _, selected, waiting in rows:
            viable = []
            for b in right:
                if any(h[x] & b for x in side if selected >> x & 1):
                    continue
                if any(not h[x] & b for x in side if waiting >> x & 1):
                    continue
                if all(bool(b >> x & 1) == (not h[x] & (b | selected)) for x in other):
                    viable.append(b)
            options.append(viable)
        for suffix in product(*options):
            inputs[tuple(row[0] | b for row, b in zip(rows, suffix))] += 1
    return inputs


def brute(h):
    """Filter the complete subsets of G by inclusion."""
    cliques = [s for s in masks(len(h))
               if all(not s & nb for x, nb in enumerate(h) if s >> x & 1)]
    return [s for s in cliques if not any(s != t and s & t == s for t in cliques)]


def profile(n, rows):
    bins = [0] * (1 << len(rows))
    for x in range(n):
        mask = sum(((row >> x) & 1) << i for i, row in enumerate(rows))
        bins[mask] += 1
    return tuple(bins[1:])


def residual(h, u):
    if any(row & u for x, row in enumerate(h) if u >> x & 1):
        return None
    return sum(1 << x for x, row in enumerate(h) if not (u >> x & 1 or u & row))


def closed(h, u):
    w = residual(h, u)
    return w is not None and all(w & row for x, row in enumerate(h) if w >> x & 1)


def palette(h, u, r):
    w = residual(h, u)
    if w is None:
        return False
    # Color zero omits a vertex from the total dominating set.
    vertices = [x for x in range(len(h)) if w >> x & 1]
    for colors in product(range(r + 1), repeat=len(vertices)):
        parts = [0] * (r + 1)
        for x, color in zip(vertices, colors):
            parts[color] |= 1 << x
        if all(h[x] & w & ~parts[0] and (not c or not h[x] & parts[c])
               for x, c in zip(vertices, colors)):
            return True
    return False


def small():
    for n in range(6):
        for h in all_graphs(n):
            cliques = brute(h)
            if n <= 4:
                for seen in masks(n):
                    assert cut_test(h, seen, 2) == Counter(product(cliques, repeat=2))
            d = max([2] + [row.bit_count() for row in h])
            intersections = {(1 << n) - 1}
            for r in range(1, max(3, d) + 1):
                intersections = {a & b for a in intersections for b in cliques}
                if r == d:
                    assert intersections == {u for u in masks(n) if closed(h, u)}
                if n <= 4:
                    assert intersections == {u for u in masks(n) if palette(h, u, r)}
                if r <= 2 or (r == 3 and n <= 4):
                    assert sweep(h, r) == Counter(profile(n, t) for t in product(cliques, repeat=r))
                    assert sweep(h, r, reversed(range(n)), True) == Counter(product(cliques, repeat=r))
            if n and d == 2:
                complete = all(a & b for a, b in combinations(cliques, 2))
                assert complete == (0 in h)


def source_figure():
    triangle = graph(5, [(0, 1), (1, 2), (0, 2), (3, 4)])
    path = graph(5, [(i, i + 1) for i in range(4)])
    assert sorted(a.bit_count() for a in triangle) == sorted(a.bit_count() for a in path)
    for h, words in [(triangle, ("14", "24", "34", "15", "25", "35")),
                     (path, ("14", "24", "25", "135"))]:
        sets = [sum(1 << (int(i) - 1) for i in word) for word in words]
        assert sorted(sets) == sorted(brute(h))
        edges = {(i, j) for i, j in combinations(range(len(sets)), 2) if sets[i] & sets[j]}
        if h == triangle:
            assert edges == {(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5),
                             (0, 3), (1, 4), (2, 5)}
        else:
            assert edges == {(0, 1), (1, 2), (2, 3), (0, 3)}


def examples():
    source_figure()
    h = graph(6, ((x, x + 1) for x in range(5)))
    cliques = brute(h)
    table = [[int(a | (b << 3) in cliques) for b in (4, 2, 5)] for a in (5, 2, 1)]
    assert table == [[1, 1, 0], [0, 1, 1], [0, 0, 1]]
    assert sweep(h, 1) == {(2,): 1, (3,): 4}
    pairs = sweep(h, 2)
    assert pairs == Counter(profile(6, t) for t in product(cliques, repeat=2))
    assert [sum(m for key, m in pairs.items() if key[2] == s) for s in range(4)] == [6, 8, 7, 4]

    for d in range(2, 8):
        corona = graph(2 * d, [*combinations(range(d), 2), *((i, i + d) for i in range(d))])
        choices = brute(corona)
        leaves = ((1 << d) - 1) << d
        assert leaves in choices and len(choices) == d + 1
        assert all(c.bit_count() == d for c in choices)
        assert all(any(all(c >> i & 1 for c in family) for i in range(2 * d))
                   for family in combinations(choices, d - 1))
        assert not any(all(c >> i & 1 for c in choices if c != leaves) for i in range(2 * d))
        assert sweep(corona, 1) == {(d,): d + 1}

    for n in (3, 4, 5, 6, 7, 11, 100):
        path = graph(n, ((x, x + 1) for x in range(n - 1)))
        cycle = graph(n, ((x, (x + 1) % n) for x in range(n)))
        assert sweep(path, 1) == {(j,): comb(j + 1, n - 2*j + 1)
                                  for j in range((n + 2)//3, (n + 1)//2 + 1)}
        assert sweep(cycle, 1) == {(j,): n * comb(j, n - 2*j) // j
                                   for j in range((n + 2)//3, n//2 + 1)}
    print("Ordered pair counts on the complement of P6", sorted(pairs.items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    examples()
    small()
    print("Tuple, intersection and extremal checks passed.")
