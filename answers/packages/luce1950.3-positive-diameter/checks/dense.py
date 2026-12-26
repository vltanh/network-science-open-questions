"""Generate loopless digraphs by positive diameter and deficit from maximum size."""

from collections import Counter, defaultdict
from functools import cache
from itertools import chain, combinations, permutations, product


def upper(m, n):
    """Largest size of a loopless digraph of order m and positive diameter n."""
    if not 2 <= n <= m:
        raise ValueError("Require 2 <= n <= m")
    if n == 2:
        return m * (m - 1)
    if n == m:
        return m + (m - 1) * (m - 2) // 2
    return m * (m - 1) - n * (n - 1) // 2 - (n - 2) * (m - n - 1)


def bits(row):
    while row:
        b = row & -row
        yield b.bit_length() - 1
        row ^= b


def diameter(graph):
    """Each row is a bit mask of outneighbors. Infinity denotes a missing walk."""
    target = (1 << len(graph)) - 1
    result = 0
    for first in graph:
        distance, frontier, seen = 1, first, first
        while seen != target:
            if not frontier:
                return float("inf")
            out = 0
            for v in bits(frontier):
                out |= graph[v]
            frontier = out & ~seen
            seen |= out
            distance += 1
        result = max(result, distance)
    return result


def canonical(graph):
    """Canonical weighted digraph of true twin classes.

    Order the blocks by size and vertex degrees. Minimize the quotient
    adjacency tuple over permutations that preserve these data.
    """
    incoming = [0] * len(graph)
    for x, row in enumerate(graph):
        for y in bits(row):
            incoming[y] |= 1 << x
    twins = defaultdict(list)
    for v, row in enumerate(graph):
        twins[row | (1 << v), incoming[v] | (1 << v)].append(v)
    groups = defaultdict(list)
    for (out, inc), block in twins.items():
        groups[len(block), out.bit_count(), inc.bit_count()].append(block[0])
    weights = tuple(key[0] for key in sorted(groups) for _ in groups[key])

    def code(cells):
        order = list(chain.from_iterable(cells))
        return tuple(sum(1 << i for i, y in enumerate(order) if graph[x] >> y & 1)
                     for x in order)

    options = (permutations(groups[key]) for key in sorted(groups))
    return weights, min(map(code, product(*options)))


def realize(weights, quotient):
    """Expand a weighted quotient into an adjacency tuple."""
    blocks, start = [], 0
    for size in weights:
        blocks.append(((1 << size) - 1) << start)
        start += size
    graph = []
    for block, row in zip(blocks, quotient, strict=True):
        neighbors = block | sum(blocks[j] for j in bits(row))
        graph.extend(neighbors ^ (1 << i) for i in bits(block))
    return tuple(graph)


def profiles(height, extras, budget, earlier=0, previous=0):
    """Enumerate internal sizes with gap cost paid as each layer is chosen."""
    if height == 0:
        if extras == 0 and budget >= 0:
            yield (), budget
        return
    for b in range(extras + 1):
        balance = budget - earlier * b
        if balance < 0:
            break
        for tail, t in profiles(height - 1, extras - b, balance, earlier + previous, b):
            yield (1 + b,) + tail, t


def complete(sizes, returning=False):
    """The endpoint in position n coincides with the root for a return."""
    n = len(sizes) + 1
    layers = [0] + [i for i, a in enumerate(sizes, 1) for _ in range(a)]
    if not returning:
        layers.append(n)
    target = [n if returning else 0] + layers[1:]
    graph = tuple(sum(1 << y for y, j in enumerate(target) if x != y and j <= i + 1)
                  for x, i in enumerate(layers))
    return graph, layers


def omit(graph, missing):
    result = list(graph)
    for x, y in missing:
        assert result[x] >> y & 1
        result[x] ^= 1 << y
    return tuple(result)


def holes(graph, layers, t):
    if t == 0:
        yield ()
        return
    arcs = ((x, y) for x, row in enumerate(graph) for y in bits(row))
    if t <= 2:
        # The automorphisms permuting each layer are transitive on each arc type.
        samples = {(layers[x], layers[y]): (x, y) for x, y in arcs}
        for arc in samples.values():
            if t == 1:
                yield (arc,)
            else:
                # Fix these endpoints individually when placing the next omission.
                colors = [(layer, v if v in arc else None) for v, layer in enumerate(layers)]
                for more in holes(omit(graph, (arc,)), colors, 1):
                    yield (arc,) + more
    else:
        yield from combinations(arcs, t)


def candidates(m, n, d):
    """Yield possible graphs and whether the first-deficit test predicts success."""
    if d < 0 or upper(m, n) - d < m:
        return
    if m == n:
        full, _ = complete((1,) * (n - 1), True)
        chords = [(i, j) for i in range(1, n) for j in range(1, i)]
        for missing in combinations(chords, d):
            yield omit(full, missing), True
        return
    if n == 2:
        full = tuple(((1 << m) - 1) ^ (1 << i) for i in range(m))
        for missing in holes(full, range(m), d):
            yield omit(full, missing), True if m >= d + 2 else None
        return
    for returning in (False, True):
        budget = d - (n - 3) * returning
        for sizes, t in profiles(n - 1, m - n - 1 + returning, budget):
            full, layers = complete(sizes, returning)
            counts = Counter(layers)
            for missing in holes(full, layers, t):
                success = None
                if t == 0:
                    success = True
                if t == 1 and (not returning or n == 3):
                    (x, y), = missing
                    i, j = layers[x], layers[y]
                    forward = (n if returning and y == 0 else j) == i + 1
                    success = not (forward and counts[i] == counts[j] == 1)
                yield omit(full, missing), success


def classes(m, n, d):
    """All isomorphism classes at this order, positive diameter and deficit."""
    return {canonical(g) for g, _ in candidates(m, n, d) if diameter(g) == n}


@cache
def cores(n, d):
    """Capped graphs for fixed n >= 3, in canonical form."""
    if n < 3 or d < 0:
        raise ValueError("Require n >= 3 and d >= 0")
    return tuple((sizes, rows) for m in range(n + 1, n + 4 * d + 4)
                 for sizes, rows in sorted(classes(m, n, d)) if max(sizes) <= d + 2)


def polynomial(n, d):
    """Coefficient of z^h / (1-z)^k indexed by the pair (h,k)."""
    return Counter((sum(sizes), sizes.count(d + 2)) for sizes, _ in cores(n, d))


def count(m, n, d):
    if m <= n or n == 2:
        return len(classes(m, n, d))
    return sum(c * (int(h == m) if k == 0 else 1 if k == 1 else m - h + 1)
               for (h, k), c in polynomial(n, d).items() if h <= m)


def representatives(m, n, d):
    """Yield representatives with m vertices and upper(m,n) - d arcs."""
    if m <= n or n == 2:
        for code in sorted(classes(m, n, d)):
            yield realize(*code)
        return
    for sizes, quotient in cores(n, d):
        slots = [i for i, a in enumerate(sizes) if a == d + 2]
        extra = m - sum(sizes)
        if extra == 0:
            yield realize(sizes, quotient)
        if extra <= 0 or not slots:
            continue
        for left in range(extra + 1) if len(slots) == 2 else (extra,):
            weights = list(sizes)
            weights[slots[0]] += left
            weights[slots[-1]] += extra - left
            yield realize(weights, quotient)


def first_deficit(m, n):
    """Unlabelled graphs with one fewer arc than the largest possible size."""
    if not 3 <= n < m:
        raise ValueError("Require 3 <= n < m")
    e = m - n - 1
    separated = 0 if e < 2 else (n - 2) * (n - 3) // 2 if e == 2 else n - 3
    forward_and_internal = 0 if not e else 3 * (n - 1) + (n - 2) * (4 * e - 5)
    backward = (1 + (n - 2) * e) * (n * (n + 1) // 2)
    returns = {3: 5 * (e + 1), 4: 2 * e + 3}.get(n, 0)
    return separated + forward_and_internal + backward + returns
