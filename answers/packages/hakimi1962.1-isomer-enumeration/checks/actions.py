"""Permutations, sparse decorations and boundary tests for degree fibres."""

from collections import deque
from functools import lru_cache
from itertools import product

from degree import Pairs


def after(p, q):
    return tuple(p[i] for i in q)


def inverse(p):
    q = list(p)
    for i, j in enumerate(p):
        q[j] = i
    return tuple(q)


def sift(elements):
    """Keep generators by eliminating a common first moved point and image."""
    table = {}
    for p in elements:
        for i in range(len(p)):
            if p[i] != i:
                key = (i, p[i])
                if key not in table:
                    table[key] = p
                    break
                p = after(inverse(table[key]), p)
    return tuple(table.values())


def orbit(identity, generators, value, act, with_stabilizer=False):
    """Least image, transport to it and generators of its stabilizer."""
    trans = {value: identity}
    todo = deque([value])
    loops = []
    while todo:
        x = todo.popleft()
        for g in generators:
            y = act(g, x)
            t = after(g, trans[x])
            if y not in trans:
                trans[y] = t
                todo.append(y)
            elif with_stabilizer:
                loops.append(after(inverse(trans[y]), t))
    best = min(trans)
    p = trans[best]
    back = inverse(p)
    return best, p, sift(after(p, after(s, back)) for s in loops)


def marks(types, requested):
    """Ordered distinct vertices of the requested types."""
    for image in product(*([i for i, x in enumerate(types) if x == t] for t in requested)):
        if len(set(image)) == len(image):
            yield image


def align(source, target, forced=()):
    """Return a type-preserving bijection extending the specified pairs."""
    room = {}
    for j, tag in enumerate(target):
        room.setdefault(tag, []).append(j)
    result = dict(forced)
    for i, j in result.items():
        if target[j] != source[i] or j not in room[target[j]]:
            return None
        room[target[j]].remove(j)
    for i, tag in enumerate(source):
        if i not in result:
            if not room.get(tag):
                return None
            result[i] = room[tag].pop()
    return tuple(result[i] for i in range(len(source)))


def covers(rows, cols, fits):
    """Check for a perfect matching by augmenting paths."""
    if len(rows) != len(cols):
        return False
    mate = {}

    def attach(row, seen):
        for col in cols:
            if col not in seen and fits(row, col):
                seen.add(col)
                if col not in mate or attach(mate[col], seen):
                    mate[col] = row
                    return True
        return False

    return all(attach(row, set()) for row in rows)


class Action(Pairs):
    def move(self, p, x):
        y = list(x)
        for (a, b), w in zip(self.pairs, x):
            y[self.idx[p[a], p[b]]] = w
        return tuple(y)

    def component_test(self, pattern, target, order, source_colours, target_colours):
        """Compare a prefix component to a target component by boundary images."""
        def fringe(piece, graph):
            return frozenset(b for a in piece for b in self.v
                             if b not in piece and graph[self.idx[a, b]])

        @lru_cache(None)
        def boundary(piece):
            result = tuple(sorted(fringe(piece, pattern)))
            assert len(result) <= 3
            return result

        @lru_cache(None)
        def fits(piece, part, images):
            link = dict(zip(boundary(piece), images))
            if len(piece) != len(part) or set(images) != fringe(part, target):
                return False
            u = min(piece, key=order.index)
            children = self.parts(pattern, piece - {u})
            for v in part:
                if source_colours[u] != target_colours[v] or any(
                        pattern[self.idx[u, a]] != target[self.idx[v, b]]
                        for a, b in link.items()):
                    continue
                link[u] = v
                other = self.parts(target, part - {v})
                if covers(children, other, lambda s, t: fits(
                        s, t, tuple(link[a] for a in boundary(s)))):
                    return True
                del link[u]
            return False

        return lambda s, t: fits(s, t, ())

    def splits(self, x):
        """Undo a merge by a unit switch increasing the component count."""
        count = len(self.parts(x))
        for a, b in self.occupied(x):
            for c, d in self.occupied(x):
                if a >= c or len({a, b, c, d}) != 4:
                    continue
                for u, v in ((c, d), (d, c)):
                    y = self.edit(x, [(a, b), (c, d)], [(a, u), (b, v)])
                    if len(self.parts(y)) > count:
                        yield y

    def lifts(self, x, i, j, size, connected):
        """Inverse edits from aligned residuals, including inverse repairs."""
        seen, queue = set(), {x}
        for _ in range(4 if connected else 1):
            seen |= queue
            for y in queue:
                yield self.edit(y, [], [(i, j)], size)
                for (a, b), w in zip(self.pairs, y):
                    if w >= size and not {i, j} & {a, b}:
                        for u, v in ((a, b), (b, a)):
                            yield self.edit(y, [(u, v)], [(i, u), (j, v)], size)
                for a in self.v:
                    if a in (i, j):
                        continue
                    for c, d in self.pairs:
                        if a not in (c, d) and min(y[self.idx[a, c]], y[self.idx[a, d]]) >= size:
                            yield self.edit(y, [(a, c), (a, d)], [(a, i), (a, j), (c, d)], size)
            if connected and _ < 3:
                queue = {z for y in queue for z in self.splits(y)} - seen
