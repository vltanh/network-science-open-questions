"""Bonds in loopless multigraphs. Edges map sorted pairs of labels to multiplicities."""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import comb, gcd


def valid(d):
    return (len(d) >= 2 and all(type(x) is int and x > 0 for x in d)
            and sum(d) % 2 == 0 and 2 * max(d) <= sum(d))


def put(edges, i, j, weight=1):
    assert i != j and weight >= 0
    if weight:
        e = (min(i, j), max(i, j))
        edges[e] = edges.get(e, 0) + weight


def fill(edges, d):
    """Realize residual demands without expanding edge bundles."""
    intervals = []
    start = 0
    for v, x in d.items():
        if x:
            intervals.append((v, start, start + x))
            start += x
    half = start // 2
    assert start == 2 * half and max(d.values(), default=0) <= half
    for (i, a, b), (j, c, e) in combinations(intervals, 2):
        overlap = min(b, e - half) - max(a, c - half)
        if overlap > 0:
            put(edges, i, j, overlap)


def parts(vertices, edges):
    adj = {i: set() for i in vertices}
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    left = set(adj)
    while left:
        todo = [left.pop()]
        group = set(todo)
        while todo:
            new = adj[todo.pop()] & left
            left.difference_update(new)
            group.update(new)
            todo.extend(new)
        yield group


def tree(edges, d, side):
    """Match color demands and switch pairs of unequal weights across components."""
    waiting = list(set(d) - side)
    supply = d.copy()
    forest = {}
    for i in side:
        while supply[i]:
            j = waiting[-1]
            x = min(supply[i], supply[j])
            forest[i, j] = x
            supply[i] -= x
            supply[j] -= x
            if not supply[j]:
                waiting.pop()
    assert not waiting
    while len(forest) < len(d) - 1:
        group = {i: a for a, p in enumerate(parts(d, forest)) for i in p}
        (i, j), (u, v) = next((x, y) for x, y in combinations(forest, 2)
                              if group[x[0]] != group[y[0]] and forest[x] != forest[y])
        w = min(forest[i, j], forest[u, v])
        for e in ((i, j), (u, v)):
            forest[e] -= w
            if forest[e] == 0:
                del forest[e]
        forest[i, v] = forest[u, j] = w
    for (i, j), w in forest.items():
        put(edges, i, j, w)


def split(d):
    if len(d) < 2:
        return None
    g = gcd(*d.values())
    s = sum(d.values()) // g
    if s % 2 or s < 2 * len(d) - 2:
        return None
    target = s // 2
    back = {0: None}
    for i, x in d.items():
        x //= g
        for j in list(back):
            if j + x <= target:
                back.setdefault(j + x, (i, j))
        if target in back:
            side = set()
            while target:
                v, target = back[target]
                side.add(v)
            return side
    return None


def remove(d, i, j):
    return {u: v - (d[i] if u == j else 0) for u, v in d.items() if u != i}


def sparse(edges, d):
    while len(d) >= 4:
        order = sorted(d, key=d.get)
        i, j = order[0], order[-1]
        put(edges, i, j, d[i])
        d = {u: v for u, v in remove(d, i, j).items() if v}
    fill(edges, d)


def lower_free(d):
    """Optimize disjoint tree lists by multiplicity vectors."""
    by_degree = defaultdict(list)
    for i, w in d.items():
        by_degree[w].append(i)
    labels = list(by_degree.values())
    values = list(by_degree)
    counts = tuple(map(len, labels))
    edges = {}

    def take(ids):
        return {i: w for w, block, k in zip(values, labels, ids) for i in block[:k]}

    # Every component has order at least two. At odd order one must have order at
    # least three, and a constant list of odd order cannot have an odd tree.
    if all(k % 2 == 0 for k in counts) or len(values) == 1:
        for block in labels:
            while len(block) >= 2 and len(block) != 3:
                i, j = block.pop(), block.pop()
                put(edges, i, j, d[i])
            fill(edges, {i: d[i] for i in block})
        return len(edges), edges

    @lru_cache(maxsize=None)
    def is_tree(ids):
        return split(take(ids)) is not None

    @lru_cache(maxsize=None)
    def best(ids):
        block = [w for w, c in zip(values, ids) for _ in range(c)]
        if not block:
            return 0, None
        if not valid(block):
            return -1, None
        number, choice = 0, None
        for sub in product(*(range(c + 1) for c in ids)):
            if not is_tree(sub):
                continue
            rem = tuple(c - x for c, x in zip(ids, sub))
            score = 1 + best(rem)[0]
            if score > number:
                number, choice = score, sub
                if score == len(block) // 2:
                    break
        return number, choice

    total, group = best(counts)
    while group is not None:
        sub = take(group)
        tree(edges, sub, split(sub))
        for block, k in zip(labels, group):
            del block[:k]
        counts = tuple(c - x for c, x in zip(counts, group))
        group = best(counts)[1]
    sparse(edges, take(counts))
    return len(d) - total, edges


def triangle_possible(d):
    """The connected n−2 test for support blocks."""
    n = len(d)
    a = sorted(d.values())
    if n < 3 or 2 * a[-1] >= sum(a):
        return False
    s = sum(a) // gcd(*a)
    if s < (2 * n - 3 if s % 2 else 2 * n):
        return False
    x, y, z = a[0], a[-2], a[-1]
    return not (a[-3] == x < y and y + z > (n - 2) * x
                and (z - y - (n - 2) * x) % (2 * x) == 0)


def cycle(edges, nodes, first=1, second=1):
    for k, (i, j) in enumerate(zip(nodes, nodes[1:] + nodes[:1])):
        put(edges, i, j, first if k % 2 == 0 else second)


def balanced_cycles(edges, d, b):
    q, z = divmod(len(d) - 1, b)
    left = {i: x // 2 for i, x in d.items()}
    right = {j: 1 + q + (j < z) for j in range(b)}
    blocks = [[] for _ in range(b)]
    while left:
        i, j = min(left, key=left.get), min(right, key=right.get)
        if left[i] == 1:
            j = max(right, key=right.get)
        else:
            i = max(left, key=left.get)
        blocks[j].append(i)
        for stock, key in ((left, i), (right, j)):
            stock[key] -= 1
            if not stock[key]:
                del stock[key]
    for nodes in blocks:
        cycle(edges, nodes)


def paired_triangles(edges, d):
    while len(d) > 5 and len(set(d.values())) > 1:
        order = sorted(d, key=d.get)
        i, j = order[0], order[-1]
        put(edges, i, j, d[i])
        d = remove(d, i, j)
    order = sorted(d, key=d.get)
    if len(d) == 4:
        cycle(edges, order, 1, d[order[0]] - 1)
        return
    path = order[4:]
    stock = d.copy()
    for k, (i, j) in enumerate(zip(path, path[1:])):
        w = 2 if k % 2 else d[path[0]] - 2
        put(edges, i, j, w)
        stock[i] -= w
        stock[j] -= w
    x, y = path[0], path[-1]
    a = 2 if x == y else stock[x]
    b = stock[y] - (a if x == y else 0)
    fill(edges, {order[0]: d[order[0]], order[1]: d[order[1]], x: a})
    fill(edges, {order[2]: d[order[2]], order[3]: d[order[3]], y: b})


def lower_connected(d):
    n, m, g = len(d), sum(d.values()) // 2, gcd(*d.values())
    edges = {}
    side = split(d)
    if side is not None:
        tree(edges, d, side)
        return n - 1, edges
    if 2 * m // g >= 2 * n - 3:
        while len(d) > 3:
            i, j = next((i, j) for i in d for j in d if d[i] < d[j]
                        and triangle_possible(remove(d, i, j)))
            put(edges, i, j, d[i])
            d = remove(d, i, j)
        fill(edges, d)
        return n, edges
    if g == 2:
        blocks = m - n + 1
        balanced_cycles(edges, d, blocks)
    else:
        blocks = n - 3
        paired_triangles(edges, d)
    q, z = divmod(n - 1, blocks)
    return blocks * comb(q + 1, 2) + z * (q + 1), edges

# Each row specifies the order, edges, charge gamma and excess Q(J) minus size.
def path(s):
    return tuple((i, i + 1) for i in range(s - 1))


TRIANGLE = path(3) + ((0, 2),)
K4 = tuple(combinations(range(4), 2))
TABLE = {
    "P3": (3, path(3), 2, 1),
    "P4": (4, path(4), 4, 2),
    "C4": (4, path(4) + ((0, 3),), 11, 5),
    "C5": (5, path(5) + ((0, 4),), 10, 5),
    "star": (4, ((0, 1), (0, 2), (0, 3)), 10, 4),
    "T1": (4, TRIANGLE + ((2, 3),), 8, 4),
    "T2": (5, TRIANGLE + ((2, 3), (3, 4)), 10, 5),
    "diamond": (4, K4[:-1], 9, 5),
    "K4": (4, K4, 7, 5),
}


def motifs(start=0, budget=11):
    yield ()
    for j, name in enumerate(TABLE):
        cost = TABLE[name][2]
        if j >= start and cost <= budget:
            for suffix in motifs(j, budget - cost):
                yield (name,) + suffix


def combine(names, triangles=0, pairs=0):
    missing = []
    offset = 0
    for name in names:
        size, edges, _, _ = TABLE[name]
        missing.extend((x + offset, y + offset) for x, y in edges)
        offset += size
    for _ in range(triangles):
        missing.extend((x + offset, y + offset) for x, y in TRIANGLE)
        offset += 3
    missing.extend((offset + 2 * j, offset + 2 * j + 1) for j in range(pairs))
    return missing


def parameters(d):
    n = len(d)
    h = comb(n, 2) - sum(d) // 2
    k = sum(x <= n - 3 for x in d)
    a = max((sum(max(0, n - 1 - x) for x in d) + 1) // 2, h + max(0, max(d) - n + 1))
    return h, a, max(k, 2 * a - n)


def menu(d):
    """Yield candidate deficits, exceptional names, triangles and pairs for small loss."""
    n = len(d)
    if n < 9 or min(d) < n - 4:
        return
    h, a, b = parameters(d)
    left = [n - 1 - x for x in d]
    low = [sum(x >= p for x in left) for p in range(4)]
    for t in range(a, a + 4):
        high = [sum(x + t - h >= p for x in left) for p in range(4)]
        for names in motifs():
            omitted = combine(names)
            remaining = t - len(omitted)
            degree = Counter(i for e in omitted for i in e)
            count3 = sum(x >= 3 for x in degree.values())
            if not low[3] <= count3 <= high[3]:
                continue
            count2 = sum(x >= 2 for x in degree.values())
            count1 = len(degree) + 2 * remaining
            lower = max(0, (count1 - high[1] + 2) // 3, (low[2] - count2 + 2) // 3)
            upper = min(remaining // 3, (high[2] - count2) // 3, (count1 - low[1]) // 3)
            if lower > upper:
                continue
            loss = t + lower + sum(TABLE[name][3] for name in names)
            if 3 * loss - 3 * a - b <= 11:
                yield loss, names, lower, remaining - 3 * lower


def complete(d, pairs):
    """Assign missing degrees in reverse order and fill residual demands."""
    n = len(d)
    deg = Counter(i for e in pairs for i in e)
    order = sorted(range(n), key=lambda i: -deg[i])
    assign = dict(zip(order, sorted(range(n), key=d.__getitem__)))
    omitted = {tuple(sorted((assign[i], assign[j]))) for i, j in pairs}
    edges = {e: 1 for e in combinations(range(n), 2) if e not in omitted}
    fill(edges, {assign[i]: d[assign[i]] - n + 1 + deg[i] for i in order})
    return edges


def masks(n, edges):
    out = [0] * n
    for i, j in edges:
        out[i] |= 1 << j
        out[j] |= 1 << i
    return out


def components(adj, vertices):
    while vertices:
        component = todo = vertices & -vertices
        while todo:
            bit = todo & -todo
            more = adj[bit.bit_length() - 1] & vertices & ~component
            todo = (todo ^ bit) | more
            component |= more
        yield component
        vertices ^= component


def subsets(mask):
    sub = mask
    while sub:
        yield sub
        sub = (sub - 1) & mask


def connected_set(adj, mask):
    return next(components(adj, mask)) == mask


def lost(adj, group):
    return sum(not connected_set(adj, s) for s in subsets(group))


def bonds(n, edges):
    """Count bonds, ignoring multiplicity. The cost can be exponential in n."""
    adj = masks(n, edges)
    full = (1 << n) - 1
    inverse = [full ^ (1 << i) ^ a for i, a in enumerate(adj)]

    def on(group):
        size = group.bit_count()
        if size <= 2:
            return int(size == 2)
        ids = [i for i in range(n) if group >> i & 1]
        degrees = [(adj[i] & group).bit_count() for i in ids]
        if sum(degrees) == 2 * (size - 1):
            return size - 1
        if all(x == 2 for x in degrees):
            return comb(size, 2)
        cores = list(components(inverse, group))
        if len(cores) > 1:
            loss = sum(lost(adj, c) for c in cores)
            correction = len(cores) == 2 and all(not connected_set(adj, c) for c in cores)
            return (1 << (size - 1)) - 1 - loss + correction
        for i in ids:
            pieces = list(components(adj, group ^ (1 << i)))
            if len(pieces) > 1:
                return sum(on(p | (1 << i)) for p in pieces)
        return sum(connected_set(adj, s) and connected_set(adj, group ^ s)
                   for s in subsets(group ^ (group & -group)))

    return sum(on(group) for group in components(adj, full))


def hub_finish(d, v, core):
    stock = dict(enumerate(d))
    edges = {}
    for i, j in core:
        put(edges, i, j)
        stock[i] -= 1
        stock[j] -= 1
    for i, x in stock.items():
        if i != v:
            put(edges, i, v, x)
    return edges


def hub_search(d, order, r, connected):
    v = order[-1]
    active = order[max(0, len(d) - 1 - 2 * r):-1]
    ids = [*active, v]
    best = -1
    witness = None
    pairs = list(combinations(range(len(active)), 2))
    for core in combinations_with_replacement(pairs, r):
        used = Counter(i for e in core for i in e)
        if any(used[i] > d[w] for i, w in enumerate(active)):
            continue
        edges = hub_finish([d[i] for i in ids], len(active), core)
        if connected and len(list(parts(range(len(ids)), edges))) != 1:
            continue
        value = bonds(len(ids), edges) + len(d) - len(ids)
        if value > best:
            best, witness = value, [(ids[i], ids[j]) for i, j in core]
    assert witness is not None
    return best, hub_finish(d, v, witness)


def missing_search(d, a, h, connected):
    n = len(d)
    active = min(n, 6 * a)
    pairs = list(combinations(range(active), 2))
    sorted_d = sorted(d)
    best, witness = -1, None
    forced = [max(0, n - 1 - x) for x in d]
    triples = (sum(comb(x, 2) for x in forced) + 2) // 3
    larger = comb(max(forced), 3)
    for t in range(max(a, max(forced)), min(3 * a, len(pairs)) + 1):
        if n >= 9 and best >= (1 << (n - 1)) - 1 - min(1 << (n - 2), t + triples + larger):
            break
        for omitted in combinations(pairs, t):
            degrees = [0] * n
            for i, j in omitted:
                degrees[i] += 1
                degrees[j] += 1
            degrees.sort(reverse=True)
            if any(not 0 <= x + j - n + 1 <= t - h for x, j in zip(sorted_d, degrees)):
                continue
            graph = set(pairs).difference(omitted)
            if active < n:
                loss = lost(masks(active, graph), (1 << active) - 1)
                value = (1 << (n - 1)) - 1 - loss
            else:
                if connected and len(list(parts(range(n), graph))) != 1:
                    continue
                value = bonds(n, graph)
            if value > best:
                best, witness = value, omitted
    assert witness is not None
    return best, complete(d, witness)

def greedy(d, labels, r):
    """Return a tree and the number of its nonempty connected vertex sets."""
    budget = r - 1
    degrees = []
    for v in labels:
        increase = min(budget, d[v] - 1)
        degrees.append(1 + increase)
        budget -= increase
    children = [[] for _ in labels]
    cursor = 1
    for i, x in enumerate(degrees):
        end = cursor + x - int(i > 0)
        children[i] = list(range(cursor, end))
        cursor = end
    assert cursor == len(labels)
    counts = [1] * len(labels)
    tree_edges = []
    for i in reversed(range(len(labels))):
        for j in children[i]:
            counts[i] *= 1 + counts[j]
            tree_edges.append((labels[i], labels[j]))
    return tree_edges, sum(counts)


def upper(d, connected):
    h, a, _ = parameters(d)
    n = len(d)
    order = sorted(range(n), key=d.__getitem__)
    v = order[-1]
    r = sum(d) // 2 - d[v]
    if a == 0:
        return (1 << (n - 1)) - 1, complete(d, [])
    if n >= 7:
        groups = Counter(max(1, n - x) for x in d)
        excess = [max(x - n + 1, 0) for x in d]
        if (2 * max(groups) <= n and all(k % p == 0 for p, k in groups.items())
                and 2 * max(excess) <= sum(excess)):
            sizes = [p for p, k in groups.items() for _ in range(k // p)]
            loss = sum((1 << p) - p - 1 for p in sizes) - int(len(sizes) == 2)
            start = 0
            omitted = []
            for size in sizes:
                omitted.extend(combinations(range(start, start + size), 2))
                start += size
            return (1 << (n - 1)) - 1 - loss, complete(d, omitted)
    p = n - d[v]
    if p >= 2 and n % p == 0 and len(set(d)) == 1:
        q = n // p
        omitted = [e for start in range(0, n, p)
                   for e in combinations(range(start, start + p), 2)]
        return (1 << (n - 1)) - 1 - q * ((1 << p) - p - 1) + (q == 2), complete(d, omitted)
    if r == 0 or all(d[i] == 2 for i in order[:-1]):
        core = list(zip(order[:r], order[1:r + 1]))
        return n - 1 + comb(r + 1, 2), hub_finish(d, v, core)
    if r + 2 <= n and d[order[-r - 2]] >= 2:
        core, count = greedy(d, order[-r - 2:-1][::-1], r)
        if r < 3 or count - r - 1 > (1 << (r - 1)) + 1:
            return n - 2 - r + count, hub_finish(d, v, core)
    chosen = min(menu(d), default=None)
    if chosen is not None:
        loss, names, triangles, pairs = chosen
        return (1 << (n - 1)) - 1 - loss, complete(d, combine(names, triangles, pairs))
    assert n < 9 or min(d) < n - 3 or a > n - 1
    # Compare the sizes of the two search spaces using only polynomial-length integers.
    m = comb(min(n, 6 * a), 2)
    hub = comb(min(n - 1, 2 * r), 2)
    if r <= m and comb(hub + r - 1, r) <= sum(comb(m, j) for j in range(a, min(m, 3*a) + 1)):
        return hub_search(d, order, r, connected)
    return missing_search(d, a, h, connected)


def optimum(degrees, maximize=False, connected=False):
    """Return (bond count, edge dictionary), or None for an empty family."""
    d = tuple(degrees)
    if not valid(d) or connected and sum(d) < 2 * (len(d) - 1):
        return None
    if maximize:
        return upper(d, connected)
    demands = dict(enumerate(d))
    return lower_connected(demands) if connected else lower_free(demands)


def minimum(degrees, connected=False):
    result = optimum(degrees, connected=connected)
    return None if result is None else result[0]


def maximum(degrees, connected=False):
    result = optimum(degrees, True, connected)
    return None if result is None else result[0]
