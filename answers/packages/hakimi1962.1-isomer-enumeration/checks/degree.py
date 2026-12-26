"""Labelled enumeration and paths in a prescribed-degree fibre.

An edge vector gives multiplicities in lexicographic order on pairs i < j.
An inactive vertex has residual degree zero. Connectivity of a residual
graph means connectivity on its active vertices.
"""

from itertools import combinations, product


def plus(x, y, scale=1):
    return tuple(a + scale * b for a, b in zip(x, y))


def minus(x, y):
    return plus(x, y, -1)


def feasible(d, connected):
    s, t = sum(x > 0 for x in d), sum(d)
    return (min(d, default=0) >= 0 and t % 2 == 0 and
            2 * max(d, default=0) <= t and (not connected or t >= 2 * (s - 1)))


class Pairs:
    def __init__(self, n):
        self.v = tuple(range(n))
        self.pairs = tuple(combinations(self.v, 2))
        self.idx = {pair: k for k, pair in enumerate(self.pairs)}
        self.idx.update({(j, i): k for k, (i, j) in enumerate(self.pairs)})
        self.zero = (0,) * len(self.pairs)

    def edit(self, x, removed, added, scale=1):
        y = list(x)
        for e in removed:
            y[self.idx[e]] -= scale
        for e in added:
            y[self.idx[e]] += scale
        return tuple(y)

    def deg(self, x):
        d = [0] * len(self.v)
        for (a, b), w in zip(self.pairs, x):
            d[a] += w
            d[b] += w
        return tuple(d)

    def occupied(self, x):
        return (e for e, w in zip(self.pairs, x) if w)

    def parts(self, x, vertices=None):
        """Connected components of the indicated induced subgraph."""
        if vertices is None:
            vertices = {v for e in self.occupied(x) for v in e}
        left = set(vertices)
        out = []
        while left:
            stack = [min(left)]
            left.remove(stack[0])
            group = set(stack)
            while stack:
                v = stack.pop()
                new = {w for w in left if x[self.idx[v, w]]}
                stack.extend(sorted(new))
                left -= new
                group |= new
            out.append(frozenset(group))
        return out

    def connected(self, x):
        return len(self.parts(x)) <= 1

    def interval(self, prefix, d, x, lo, hi, connected):
        """Test whether the remaining degrees fit the next row's box."""
        h = d[x]
        rest = range(x + 1, len(d))
        t = sum(d[i] for i in rest) - h
        if t < 0 or t % 2:
            return False
        lower = {i: max(0, lo[i], d[i] - t // 2) for i in rest}
        upper = {i: min(hi[i], d[i]) for i in rest}
        slack = h - sum(lower.values())
        if slack < 0 or h > sum(upper.values()) or any(
                lower[i] > upper[i] for i in rest):
            return False
        if not connected:
            return True
        groups = self.parts(prefix, self.v)
        room = mass = 0
        option = []
        outside = len(groups)
        for group in groups:
            tail = [i for i in group if i > x]
            r = sum(d[i] for i in tail)
            u = sum(upper[i] for i in tail)
            if x not in group and not r:
                return False
            if x in group or any(lower[i] for i in tail):
                room += u
                mass += r
                outside -= 1
            elif u:
                option.append((u, r))
        for u, r in sorted(option, reverse=True)[:slack]:
            room += u
            mass += r
            outside -= 1
        return room >= h and t // 2 >= outside and (not outside or mass > h)

    def labelled(self, degrees, connected=False, required=None, auxiliary=None):
        """Generate by interval bisection. Auxiliary edges enter only the connectivity test."""
        degrees = tuple(degrees)
        n = len(degrees)
        if not n or min(degrees) <= 0:
            raise ValueError("Use a nonempty sequence of positive degrees.")
        links = self.zero if auxiliary is None else tuple(auxiliary)
        if len(links) != len(self.pairs) or min(links, default=0) < 0:
            raise ValueError("Invalid auxiliary graph.")
        if not feasible(degrees, connected and not any(links)):
            return
        prefix = self.zero if required is None else tuple(required)
        if len(prefix) != len(self.pairs) or min(prefix, default=0) < 0:
            raise ValueError("Invalid edge lower bounds.")
        d = minus(degrees, self.deg(prefix))
        if not feasible(d, False):
            return
        initial = (0,) * n
        stack = [(prefix, d, 0, initial, d)]
        while stack:
            prefix, d, x, lo, hi = stack.pop()
            if not self.interval(plus(prefix, links), d, x, lo, hi, connected):
                continue
            if x == n - 1:
                yield prefix
                continue
            for y in range(x + 1, n):
                if lo[y] < hi[y]:
                    mid = (lo[y] + hi[y]) // 2
                    stack.append((prefix, d, x, lo[:y] + (mid + 1,) + lo[y+1:], hi))
                    stack.append((prefix, d, x, lo, hi[:y] + (mid,) + hi[y+1:]))
                    break
            else:
                after = list(d)
                after[x] = 0
                graph = list(prefix)
                for y in range(x + 1, n):
                    graph[self.idx[x, y]] += lo[y]
                    after[y] -= lo[y]
                stack.append((tuple(graph), tuple(after), x + 1, initial, tuple(after)))

    def reductions(self, x, i, j, size):
        """All heavy-neighbour reductions at the given vertices."""
        if x[self.idx[i, j]] >= size:
            yield self.edit(x, [(i, j)], [], size)
            return
        def neighbours(u):
            return [a for a in self.v if a not in (i, j) and x[self.idx[u, a]] >= size]
        for a, b in product(neighbours(i), neighbours(j)):
            taken = [(i, a), (j, b)]
            if a != b:
                yield self.edit(x, taken, [(a, b)], size)
            else:
                for (c, d), w in zip(self.pairs, x):
                    if a not in (c, d) and w >= size:
                        yield self.edit(x, taken + [(c, d)], [(c, a), (d, a)], size)

    def merges(self, x, frozen):
        """Join components using a nonbridge and a second free edge."""
        parts = self.parts(x)
        active = set().union(*parts)
        free = list(self.occupied(minus(x, frozen)))
        for a, b in free:
            side = next(p for p in parts if a in p)
            reduced = self.edit(x, [(a, b)], [])
            if len(self.parts(reduced, active)) > len(parts):
                continue
            for c, d in free:
                if c not in side:
                    for u, v in [(c, d), (d, c)]:
                        yield self.edit(reduced, [(u, v)], [(a, u), (b, v)])

    def repaired(self, x, connected):
        if not connected or self.connected(x):
            yield x
        else:
            for y in self.merges(x, self.zero):
                yield from self.repaired(y, True)

    def promote(self, x, target, connected):
        """Promote a dyadic portion of the largest deficit and repair free edges."""
        fixed = tuple(map(min, x, target))
        free = minus(x, fixed)
        missing = minus(target, fixed)
        amount = max(missing)
        i, j = self.pairs[missing.index(amount)]
        size = 1 << (amount.bit_length() - 1)
        while True:
            lower = next(self.reductions(free, i, j, size), None)
            if lower is not None:
                break
            size //= 2
            assert size > 0
        fixed = self.edit(fixed, [], [(i, j)], size)
        y = plus(fixed, lower)
        if connected:
            while not self.connected(y):
                y = next(self.merges(y, fixed))
        return y, size

    def path(self, start, target, connected=False):
        """Walk in the labelled fibre using dyadic packets, excluding start."""
        x = start
        while x != target:
            x, _ = self.promote(x, target, connected)
            yield x
