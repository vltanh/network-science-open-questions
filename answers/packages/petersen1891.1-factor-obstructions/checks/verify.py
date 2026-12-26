"""Finite checks for Leaves and cycle packings in Petersen's primitive graphs."""
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb


def clique(vertices):
    return list(combinations(vertices, 2))


def degrees(n, edges):
    row = [0] * n
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v
        row[u] += 1
        row[v] += 1
    return row


def cycle(vertices):
    v = list(vertices)
    return list(zip(v, v[1:] + v[:1]))


def optimum(n, edges, costs=None, full=False):
    """Branch on the incident edges of one vertex at a time.

    With full=False an untouched vertex can be skipped or take two
    edges. A partially covered vertex always needs exactly one more.
    """
    if costs is None:
        costs = [1] * len(edges)
    incident = [[] for _ in range(n)]
    for (u, v), cost in zip(edges, costs, strict=True):
        incident[u].append((v, cost))
        incident[v].append((u, cost))

    @cache
    def best(state):
        if not any(state):
            return 0
        choices = []
        for v, need in enumerate(state):
            if not need:
                continue
            available = [(u, c) for u, c in incident[v] if state[u]]
            can_skip = need == 2 and not full
            choices.append((comb(len(available), need) + can_skip,
                            v, need, can_skip, available))
        _, v, need, skip, options = min(choices)
        reduced = list(state)
        reduced[v] = 0
        value = best(tuple(reduced)) if skip else None
        for selected in combinations(options, need):
            new = reduced.copy()
            score = 0
            for u, cost in selected:
                new[u] -= 1
                score += cost
            if min(new) < 0:
                continue
            tail = best(tuple(new))
            if tail is not None and (value is None or tail + score > value):
                value = tail + score
        return value

    return best((2,) * n)


def components(vertices, edges):
    remaining = set(vertices)
    while remaining:
        group = {remaining.pop()}
        while True:
            neighbors = {u for u, v in edges if v in group}
            neighbors |= {v for u, v in edges if u in group}
            grow = remaining & neighbors
            if not grow:
                break
            group |= grow
            remaining -= grow
        yield group


def cuts(n, edges):
    for side in range(1, 1 << (n - 1)):
        yield [i for i, (u, v) in enumerate(edges)
               if ((side >> u) ^ (side >> v)) & 1]


def check_small(n, edges):
    # Enumerate edge subsets as a separate check of the optimization.
    labels = range(len(edges))
    sizes = [len(f) for r in range(n + 1) for f in combinations(labels, r)
             if set(degrees(n, [edges[i] for i in f])) <= {0, 2}]
    size = max(sizes)
    assert size == optimum(n, edges)
    d = 5
    vertices = set(range(n))
    deg = degrees(n, edges)
    deficit = d * n - 2 * len(edges)
    loss = n - size
    odd_test = profile = majority = reservoir = False
    neighbors = [{v for e in edges if u in e for v in e if u != v}
                 for u in range(n)]
    eta = 0
    cut_sizes = [len(c) for c in cuts(n, edges)]
    h = min(cut_sizes)
    for parts in product(range(3), repeat=n):
        a, b = [{i for i, j in enumerate(parts) if j == t} for t in (0, 1)]
        nbrs = {v for u in a for v in neighbors[u]}
        if nbrs & a:
            continue
        majority |= 2 * len(a) > n
        eta = max(eta, len(a) - len(nbrs))
        rest = vertices - a - b
        pairs = [(sum(u in a and v in group or v in a and u in group
                      for u, v in edges),
                  sum(u in b and v in group or v in b and u in group
                      for u, v in edges))
                 for group in components(rest, edges)]
        sigma = len(a) - len(b) - sum(x // 2 for x, _ in pairs)
        inside = sum(u in b and v in b for u, v in edges)
        penalty = sum((d - 4) * (x // 2) + x + y - 2 * (x % 2)
                      for x, y in pairs)
        assert deficit == (d * sigma + 2 * inside + penalty
                           + 2 * sum(d - deg[v] for v in b)
                           + sum(d - deg[v] for v in rest))
        odd_test |= sigma > 0
        if (len(a) == len(b) + 1 and not inside
                and all(deg[v] == d for v in vertices - a)):
            profile |= all(x == y == 1 for x, y in pairs)
            reservoir |= pairs == [(1, h - 1)]
    assert odd_test == (loss > 0)
    assert eta <= loss
    if max(deg) > d or 1 in cut_sizes:
        return
    assert d * loss <= deficit
    if h >= 2 and deficit == d:
        assert profile == odd_test
    if h >= 3:
        assert (d + 1) * loss <= deficit + eta
        if deficit <= d + h - 2:
            assert majority == (eta > 0)
            assert odd_test == (majority or (reservoir and deficit == d + h - 2))


def exhaustive():
    for n, multiplicity in [(5, 1), (4, 2)]:
        labels = clique(range(n))
        for mult in product(range(multiplicity + 1), repeat=len(labels)):
            check_small(n, [e for e, k in zip(labels, mult) for _ in range(k)])


def slope(d, h, box):
    m = h if h % 2 else h - 1
    return min(Fraction(2 * (h - 2), box),
               Fraction(2 * (h - 2) + (d - 4) * (m - 1),
                        1 + m * (box - 1)))


def short_blossoms(n, edges, y, threshold):
    # Inputs are doubled. Track the least sum at each parity of J.
    for cut in cuts(n, edges):
        if len(cut) >= threshold:
            continue
        even, odd = 0, 10 * len(edges) + 10
        for e in cut:
            a = y[e]
            even, odd = min(even+a, odd+2-a), min(odd+a, even+2-a)
        assert odd >= 2


def sharp_interpolation():
    for d, h in product(range(3, 7), range(3, 7)):
        sides = [range(0, max(d, h)), range(max(d, h), 2 * max(d, h))]
        n = 2 * max(d, h)
        inner = clique if h <= d else cycle
        internal = inner(sides[0]) + inner(sides[1])
        edges = internal + list(zip(*sides))[:h]
        assert max(degrees(n, edges)) <= d
        m = h if h % 2 else h - 1
        for box in (Fraction(1), Fraction(3, 2), Fraction(2)):
            effective = box if h <= d else Fraction(1)
            s = slope(d, h, effective)
            attained = False
            for a in (1, m):
                w = [0] * len(internal) + [1] * a + [-1] * (h - a)
                y = ([int(h > d)] * len(internal) + [int(2*effective)] * a
                     + [0] * (h - a))
                rows = [0] * n
                for (u, v), b in zip(edges, y, strict=True):
                    rows[u] += b
                    rows[v] += b
                assert max(rows) <= 4
                short_blossoms(n, edges, y, h)
                score = optimum(n, edges, w)
                assert score == a - 1
                base = Fraction(2 * sum(w), d)
                bound = base + s * (a * effective - base) / (d + s)
                assert score >= bound
                attained |= score == bound
            assert attained
        edges = clique(range(d))
        for w, r in [([1] * len(edges), Fraction(2, d - 1)),
                     ([1] + [0] * (len(edges) - 1), Fraction(d - 2))]:
            # All vertices of K_d are deficient and classes are singletons.
            assert d * optimum(d, edges, w) - 2 * sum(w) == r * sum(w)

def threshold():
    d = 5
    for h in (3, 4):
        m = d + h - 3
        a = 2 * m
        b = a + 1
        n = b + d + 1 + h % 2
        edges = [(i, m + (i + j) % m) for i in range(m) for j in range(d - 1)]
        edges += [(a, m + i) for i in range(d - 2)]
        c = set(clique(range(b, n)))
        if h % 2:
            c -= {tuple(sorted(e)) for e in cycle(range(b, b + h))}
            c -= {(i, i+1) for i in range(b + h, n, 2)}
        else:
            c -= {(i, i+1) for i in range(b, b + h, 2)}
        edges += sorted(c) + [(a, b)] + list(zip(range(m + d - 2, a),
                                                   range(b + 1, b + h), strict=True))
        assert d * n - 2 * len(edges) == d + h - 2
        assert max(degrees(n, edges)) == d
        assert not optimum(n, edges, full=True)
        assert optimum(n, edges) == n - 1
        assert optimum(n - b - 1, [(u - b - 1, v - b - 1) for u, v in c if u > b],
                       full=True) == n - b - 1
        # Traverse cuts by flipping a single vertex in Gray code order.
        row = [0] * n
        for u, v in edges:
            row[u] |= 1 << v
            row[v] |= 1 << u
        size = side = 0
        minimum = len(edges)
        for i in range(1, 1 << (n - 1)):
            bit = i & -i
            u = bit.bit_length() - 1
            delta = row[u].bit_count() - 2 * (row[u] & side).bit_count()
            size += -delta if bit & side else delta
            side ^= bit
            minimum = min(minimum, size)
        assert minimum == h


def hamiltonian(d, simple, order, deficit):
    vertices = range(order)
    if simple:
        edges = [(i, (i + j) % order)
                 for j in range(1, (d + 1)//2) for i in vertices]
        period = (order - 1)//2
        sequence = [(i * period) % order for i in vertices]
    else:
        edges = cycle(vertices) * ((d - 1)//2)
        sequence = list(vertices)
    if order % 2 == 0:
        edges.extend((i, i + order//2) for i in range(order//2))
    else:
        edges.extend(zip(sequence[::2], sequence[1::2]))
    used = (d * order - deficit)//2
    assert order <= used <= len(edges)
    assert 2 * used + deficit == d * order
    return edges[:used]


def switched(d, change):
    bip = [(i, d + j) for i in range(d) for j in range(d - 1)]
    if change:
        bip.remove((0, d))
        bip.remove((1, d + 1))
        bip += [(0, 1), (d, d + 1)]
    return bip


def assemble(d, simple, pieces, leaves, order, loss):
    """Check the proposed graph after joining the deficits by bridges."""
    all_edges = []
    stubs = []
    offset = 0
    omitted = 0
    for size, edges, missed in pieces:
        degrees_here = degrees(size, edges)
        stubs.append([offset + v for v in range(size)
                      for _ in range(d - degrees_here[v])])
        assert len(stubs[-1]) == d * size - 2 * len(edges)
        all_edges.extend((offset + u, offset + v) for u, v in edges)
        assert len(list(components(range(size), edges))) == 1
        if size == 1:
            assert missed == 1
        elif missed or edges[:size] != cycle(range(size)):
            assert size - optimum(size, edges) == missed
        offset += size
        omitted += missed
    assert (offset, omitted) == (order, loss)
    assert sum(len(s) == 1 for s in stubs) == leaves
    assert len(stubs) >= 2
    inner = len(stubs) - leaves
    bridges = [(stubs[i].pop(), stubs[i+1].pop()) for i in range(inner-1)]
    if inner:
        open_ends = [v for s in stubs[:inner] for v in s]
        bridges += list(zip(open_ends, (s.pop() for s in stubs[inner:]), strict=True))
    else:
        bridges = [(stubs[0][0], stubs[1][0])]
    whole = all_edges + bridges
    assert degrees(order, whole) == [d] * order
    if simple:
        assert len({tuple(sorted(e)) for e in whole}) == len(whole)
    assert len(list(components(range(order), whole))) == 1

    # Edge labels distinguish parallel edges incident to a DFS parent.
    neighbors = [[] for _ in range(order)]
    for i, (u, v) in enumerate(whole):
        neighbors[u].append((v, i))
        neighbors[v].append((u, i))
    visited, low, found = {}, {}, set()

    def visit(u, parent):
        visited[u] = low[u] = len(visited)
        for v, edge in neighbors[u]:
            if edge == parent:
                continue
            if v not in visited:
                visit(v, edge)
                low[u] = min(low[u], low[v])
                if low[v] > visited[u]:
                    found.add(edge)
            else:
                low[u] = min(low[u], visited[v])

    visit(0, -1)
    assert found == set(range(len(all_edges), len(whole)))
    return bridges


def spectra():
    for d, simple in product((5, 7), (False, True)):
        p = d + 2 if simple else 3
        leaf = (p, hamiltonian(d, simple, p, 1), 0)
        for loss in range(4):
            for s in range(2 * d + 1):
                for r in range(s % 2, min((d - 2) * s, d + 2), 2):
                    if r and (s < (d + 1 if simple else 2) or r + 2 > (d - 2)*s):
                        continue
                    leaves = 2 + r + (d - 2) * loss
                    order = p * leaves + loss + s
                    core = [(1, [], 1)] * loss
                    if r:
                        core.append((s, hamiltonian(d, simple, s, r+2), 0))
                        extra_leaf = leaf
                    else:
                        extra_leaf = (p+s, hamiltonian(d, simple, p+s, 1), 0)
                    assemble(d, simple, core + [leaf]*(leaves-1) + [extra_leaf],
                             leaves, order, loss)
        if not simple:
            continue
        j = 3
        leaves = 2 + j * (d - 2)
        order = p * leaves + j * (2*d - 1)
        fixed = None
        for changes in product((False, True), repeat=j):
            blocks = [(2*d - 1, switched(d, b), int(not b)) for b in changes]
            bridges = assemble(d, True, blocks + [leaf]*leaves,
                               leaves, order, j - sum(changes))
            if fixed is None:
                fixed = bridges
            assert fixed == bridges

    bip = [(i, j) for i in range(5) for j in (5, 6)]
    leaf = (7, hamiltonian(5, True, 7, 1), 0)
    assemble(5, True, [(7, bip, 3)] + [leaf]*15, 15, 112, 3)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    exhaustive()
    print("Local obstruction, profile and loss tests passed.")
    sharp_interpolation()
    print("Signed interpolation and stability examples passed.")
    threshold()
    print("The simple threshold examples passed.")
    spectra()
    print("Tree realizations and labelled switches passed.")
