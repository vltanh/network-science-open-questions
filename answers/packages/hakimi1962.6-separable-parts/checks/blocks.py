"""Block counts and compressed witnesses for lists of positive multidegrees."""

from collections import defaultdict
from itertools import combinations
from math import gcd, prod


def valid(d):
    return len(d) >= 2 and min(d) > 0 and sum(d) % 2 == 0 and 2 * max(d) <= sum(d)


def profile_gap(frequencies):
    """A degree list with an internal connected gap, or None if none exists."""
    h = sorted(frequencies, reverse=True)
    if not h or any(type(x) is not int or x <= 0 for x in h):
        raise ValueError("Expected positive frequencies")
    n = sum(h)
    if n < 5:
        return [2, 2, 4, 4] if h == [2, 2] else None
    if sum(i * count for i, count in enumerate(h, 1)) >= 2 * n - 1:
        return None
    if len(h) == 1:
        return None if n % 2 else [3] * n
    if h == [n - 1, 1]:
        return [1 + n % 2] + [3] * (n - 1)
    return [2 * i for i, count in enumerate(h, 1) for _ in range(count)]


def hard_degrees(items, precision):
    """Encode Partition with pairwise coprime odd degrees of ratio at most 1+1/precision."""
    xs = list(items)
    if len(xs) < 2 or any(type(x) is not int or x <= 0 for x in [precision, *xs]):
        raise ValueError("Expected at least two positive items and a positive precision")
    radix = 1 + sum(xs)
    offsets = [radix * 3 ** i + t for i, x in enumerate(xs) for t in (0, x)]
    c = 2 * prod(abs(x - y) for x, y in combinations(offsets, 2))
    a = 1 + c * ((precision + 1) * sum(offsets) + len(offsets) + 4)
    return [a + c * x for x in offsets]


def minimum(degrees, connected=False):
    """Least possible count. Return None if the admissible family is empty."""
    d = tuple(degrees)
    if not valid(d):
        return None
    n, m, leaves = len(d), sum(d) // 2, d.count(1)
    hub = n - 1 - m + max(d)
    if connected:
        if m < n - 1:
            return None
        if m == n - 1:
            return n - 1
        return max(hub, leaves + 1)
    return max(hub, (leaves + 1) // 2 + int(n - leaves >= 2))


def tree_split(d):
    """An equal-sum color class on the original labels, or None."""
    g = gcd(*d.values())
    s = sum(d.values()) // g
    if s % 2 or s < 2 * len(d) - 2:
        return None
    target = s // 2
    back = {0: None}
    for i, x in d.items():
        x //= g
        for u in list(back):
            if u + x <= target:
                back.setdefault(u + x, (i, u))
        if target in back:
            group = set()
            while target:
                j, target = back[target]
                group.add(j)
            return group
    return None


def capped(d, connected):
    """Maximum capped at n-2. Assumes a valid list and, if requested, connectivity."""
    n, m, g = len(d), sum(d) // 2, gcd(*d)
    s = 2 * m // g
    if m < n - 1:
        return m
    if s >= 2 * n - (3 if connected else 4):
        return n - 2
    if g == 2:
        return s - n + 1 if connected else s // 2
    return n - 3


def maximum(degrees, connected=False):
    """Greatest possible count. Only the test at n-1 uses subset sums."""
    d = tuple(degrees)
    if minimum(d, connected) is None:
        return None
    if tree_split(dict(enumerate(d))) is not None:
        return len(d) - 1
    return capped(d, connected)


def triangle(d):
    """Test for a support consisting of a triangle with attached trees."""
    n = len(d)
    if n < 3 or sum(d) <= 2 * d[-1]:
        return False
    s = sum(d) // gcd(*d)
    if s < (2 * n - 3 if s % 2 else 2 * n):
        return False
    a, u, v, k = d[0], d[-2], d[-1], n - 2
    return not (d[k - 1] == a < u and u + v > k * a and (v - u - k * a) % (2 * a) == 0)


def hubs(d, b):
    """Return local hub degree in a common block, or one for a bridge path."""
    u, v = d[-2:]
    delta = (v - u) // 2
    j, rem = divmod(b - 1 - delta, 2)
    p = u - 2 * j
    if not rem and j >= 0 and p >= 2 and b <= len(d) - 1:
        return p
    if u % 2 and (u + v) // 2 <= b <= len(d) - 1:
        return 1
    return None


def below_rank(d, b, connected):
    """Exact count test below n-1. Input degrees in sorted order."""
    lo = minimum(d, connected)
    if lo is None or b < lo or b > capped(d, connected):
        return False
    if not connected:
        return True
    n = len(d)
    if b == n - 2:
        return triangle(d)
    if d[0] == 2 and d[-3] == 2 < d[-2]:
        return hubs(d, b) is not None
    if all(x % 2 == 0 for x in d) and b == sum(d) // 2 - n:
        return False
    if b == 2 and d[0] >= 2 and d[-1] == 3:
        return False
    if b == 4 and d[0] == d[-1] == 3:
        return False
    if b == 3 and d[0] == 1 and d[1] == d[-1] == 3:
        return False
    return True


def possible(degrees, b, connected=False):
    d = sorted(degrees)
    if minimum(d, connected) is None:
        return False
    if b == len(d) - 1:
        return tree_split(dict(enumerate(d))) is not None
    return below_rank(d, b, connected)


def spectrum(degrees, connected=False):
    d = sorted(degrees)
    return [b for b in range(1, len(d)) if possible(d, b, connected)]


def peel(d, i, j):
    e = d.copy()
    e[j] -= e.pop(i)
    return e


class Builder:
    def __init__(self):
        self.edges = defaultdict(int)

    def put(self, i, j, x):
        assert i != j
        e = min(i, j), max(i, j)
        self.edges[e] += x
        assert self.edges[e] >= 0
        if self.edges[e] == 0:
            del self.edges[e]

    def block(self, d):
        """Add one nonseparable block, including the order-two convention."""
        ids = list(d)
        if len(ids) == 2:
            i, j = ids
            assert d[i] == d[j] > 0
            self.put(i, j, d[i])
            return
        assert len(ids) >= 3 and min(d.values()) >= 2
        for i, j in zip(ids, ids[1:] + ids[:1]):
            self.put(i, j, 1)
        intervals = []
        x = 0
        for i in ids:
            y = x + d[i] - 2
            if y > x:
                intervals.append((i, x, y))
            x = y
        assert x % 2 == 0
        half = x // 2
        for (i, a, b), (j, c, e) in combinations(intervals, 2):
            overlap = min(b, e - half) - max(a, c - half)
            if overlap > 0:
                self.put(i, j, overlap)

    def minimum(self, d, connected):
        m = sum(d.values()) // 2
        h = max(d, key=d.get)
        r = m - d[h]
        leaves = [i for i in d if d[i] == 1]
        core = [i for i in d if d[i] > 1]
        t = len(core)
        if t <= 1:
            start = d[h] if t else 0
            for i in leaves[:start]:
                self.put(i, h, 1)
            for j in range(start, len(leaves), 2):
                self.put(leaves[j], leaves[j + 1], 1)
        elif r < t - 2:
            core.remove(h)
            for i, j in zip(core[:r], core[1:]):
                self.put(i, j, 1)
            for i in d:
                if i != h:
                    if i in core:
                        pos = core.index(i)
                        used = int(0 < pos <= r) + int(pos < r)
                    else:
                        used = 0
                    self.put(i, h, d[i] - used)
        else:
            q = 0 if connected else min(len(leaves) // 2, r - t + 2)
            for _ in range(q):
                self.put(leaves.pop(), leaves.pop(), 1)
            size = m - q - len(leaves)
            cap = size - t + 2
            local = {i: min(d[i], cap) for i in core}
            excess = sum(local.values()) - 2 * size
            for i in core:
                take = min(excess, local[i] - 2)
                excess -= take
                local[i] -= take
                for _ in range(d[i] - local[i]):
                    self.put(i, leaves.pop(), 1)
            assert not leaves and excess == 0
            self.block(local)

    def tree(self, d, left):
        """Match integer demands and join differently weighted edges across components."""
        right = set(d) - left
        stock = d.copy()
        edges = {}
        x, y = set(left), set(right)
        while x:
            i, j = min(x), min(y)
            w = min(stock[i], stock[j])
            edges[i, j] = w
            stock[i] -= w
            stock[j] -= w
            if not stock[i]:
                x.remove(i)
            if not stock[j]:
                y.remove(j)
        assert not y
        while len(edges) < len(d) - 1:
            root = {i: i for i in d}
            for i, j in edges:
                a, b = root[i], root[j]
                root = {v: a if group == b else group for v, group in root.items()}
            (i, j), (k, l) = next((a, b) for a, b in combinations(edges, 2)
                                  if root[a[0]] != root[b[0]] and edges[a] != edges[b])
            w = min(edges[i, j], edges[k, l])
            for pair in ((i, j), (k, l)):
                edges[pair] -= w
                if edges[pair] == 0:
                    del edges[pair]
            edges[i, l] = edges[k, j] = w
        for (i, j), w in edges.items():
            self.put(i, j, w)

    def chain(self, d, ids, b, first, second):
        """Terminal triangle and block joined by alternating bundles."""
        assert b >= 3
        path = ids[2:b] + ids[-1:]
        ends = [dict((i, d[i]) for i in ids[:3]), dict((i, d[i]) for i in ids[b:])]
        weights = [first if i % 2 == 0 else second for i in range(b - 2)]
        for i, j, w in zip(path, path[1:], weights):
            self.put(i, j, w)
        ends[0][path[0]] -= weights[0]
        ends[1][path[-1]] -= weights[-1]
        for block in ends:
            self.block(block)

    def shared_cut(self, d, ids):
        """A terminal triangle shared at a vertex of largest degree."""
        h = ids[-1]
        i, j = next((i, j) for i, j in combinations(ids[:-1], 2) if d[i] == d[j])
        self.block({i: d[i], j: d[j], h: 2})
        self.block({v: d[v] - 2 * int(v == h) for v in ids if v not in (i, j)})

    def regular(self, d, ids, b):
        q = d[ids[0]]
        if b == 2:
            self.shared_cut(d, ids)
        elif b % 2 or q >= 4:
            self.chain(d, ids, b, q - 2, 2)
        else:
            assert q == 3 and b >= 6
            center, rest = ids[0], ids[1:]
            path = [center] + rest[:b - 6]
            rest = rest[b - 6:]
            for pos, (i, j) in enumerate(zip(path, path[1:])):
                self.put(i, j, 1 if pos % 2 == 0 else 2)
            for root, block in zip((path[-1], center, center), (rest[:3], rest[3:6], rest[6:])):
                self.put(root, block[0], 1)
                self.block({v: 2 if v == block[0] else 3 for v in block})

    def two_hubs(self, d, ids, b):
        u, v = ids[-2:]
        spare = ids[:-2]
        p = hubs(sorted(d.values()), b)
        left, right = (d[u] - p) // 2, (d[v] - p) // 2
        if p >= 2:
            center = {u: p, v: p}
            while len(spare) > left + right:
                center[spare.pop()] = 2
            self.block(center)
        else:
            path = [u] + [spare.pop() for _ in range(b - left - right - 1)] + [v]
            for i, j in zip(path, path[1:]):
                self.put(i, j, 1)
        for hub in [u] * left + [v] * right:
            side = {hub: 2, spare.pop(): 2}
            while len(spare) >= left + right:
                side[spare.pop()] = 2
            self.block(side)

    def special(self, d, ids, b):
        h = ids[-1]
        if d[ids[0]] == 2:
            assert b == 4 and d[h] == 3
            self.chain(d, [*ids[1:4], ids[0], *ids[4:]], b, 1, 1)
        elif d[h] == 4:
            assert b == 4
            u, v, w, z = ids[:4]
            self.block({h: 2, u: 3, v: 3})
            self.put(h, w, 2)
            self.put(w, z, 1)
            self.block({i: 2 if i == z else 3 for i in ids[3:-1]})
        else:
            assert b in (3, 5) and d[h] in (5, 6)
            self.chain(d, ids, b, 1, 2)

    def realize(self, d, b, connected):
        while True:
            ids = sorted(d, key=d.get)
            vals = [d[i] for i in ids]
            n, x, D = len(d), vals[0], vals[-1]
            if b == n - 1:
                left = tree_split(d)
                if left is None:
                    raise ValueError("The rank bound is unattainable")
                return self.tree(d, left)
            if not below_rank(vals, b, connected):
                raise ValueError("The requested count is unattainable")
            if b == minimum(vals, connected):
                return self.minimum(d, connected)
            if x == D:
                if connected or (x >= 3 and b == n - 3 and n >= 5):
                    return self.regular(d, ids, b)
                self.put(ids[0], ids[1], x)
                d = {i: d[i] for i in ids[2:]}
                b -= 1
                continue
            if connected and x == 2 and vals[-3] == 2 < vals[-2]:
                return self.two_hubs(d, ids, b)
            i = ids[0]
            options = [ids[-1]] + [j for j in ids[1:-1] if d[j] > x]
            for j in options:
                e = peel(d, i, j)
                if below_rank(sorted(e.values()), b - 1, connected):
                    self.put(i, j, x)
                    d, b = e, b - 1
                    break
            else:
                if not connected:
                    assert b == 2
                    for i, j in combinations(ids, 2):
                        if d[i] == d[j]:
                            rest = {v: d[v] for v in ids if v not in (i, j)}
                            if minimum(rest.values()) == 1:
                                self.put(i, j, d[i])
                                return self.block(rest)
                    raise AssertionError("Missing isolated pair")
                if b == 2:
                    return self.shared_cut(d, ids)
                return self.special(d, ids, b)


def realize(degrees, b, connected=False):
    """Return multiplicities indexed by pairs i<j of original list positions."""
    d = dict(enumerate(degrees))
    if minimum(d.values(), connected) is None:
        raise ValueError("No admissible realization")
    g = Builder()
    g.realize(d, b, connected)
    return dict(sorted(g.edges.items()))


def inspect(n, edges):
    """Recover degrees, components and blocks from vertex deletions in the support."""
    d = [0] * n
    nbrs = [set() for _ in d]
    for (i, j), w in edges.items():
        assert 0 <= i < j < n and type(w) is int and w > 0
        d[i] += w
        d[j] += w
        nbrs[i].add(j)
        nbrs[j].add(i)
    assert n and min(d) > 0

    def components(skip):
        count = 0
        todo = set(range(n)) - {skip}
        while todo:
            count += 1
            stack = [todo.pop()]
            while stack:
                new = nbrs[stack.pop()] & todo
                stack.extend(new)
                todo -= new
        return count

    c = components(None)
    b = c + sum(components(i) - c for i in range(n))
    return d, c, b
