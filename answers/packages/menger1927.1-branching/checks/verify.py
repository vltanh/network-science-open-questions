"""Finite checks of topology arguments in the manuscript.

Cells are nonempty sets of vertices ordered by inclusion. Open sets contain
all cofaces of each cell. Comparability components are connected components
of the resulting finite topology. These spaces need not be Hausdorff.
"""

from itertools import combinations, product


def powerset(items):
    items = list(items)
    for size in range(len(items) + 1):
        for subset in combinations(items, size):
            yield frozenset(subset)


class Cells:
    def __init__(self, cells):
        self.space = frozenset(cells)
        self.faces = {a: frozenset(b for b in self.space if b <= a)
                      for a in self.space}
        self.cofaces = {a: frozenset(b for b in self.space if a <= b)
                        for a in self.space}

    def closure(self, part):
        return frozenset().union(*(self.faces[a] for a in part))

    def interior(self, part):
        return self.space - self.closure(self.space - part)

    def frontier(self, part):
        return self.closure(part) - self.interior(part)

    def components(self, part):
        unseen = set(part)
        pieces = []
        while unseen:
            start = unseen.pop()
            todo = [start]
            found = {start}
            while todo:
                x = todo.pop()
                new = (self.faces[x] | self.cofaces[x]) & unseen
                found.update(new)
                unseen.difference_update(new)
                todo.extend(new)
            pieces.append(frozenset(found))
        return pieces


def interval(edges):
    vertices = [frozenset([x]) for x in range(edges + 1)]
    segments = [frozenset([x, x + 1]) for x in range(edges)]
    return Cells(vertices + segments)


def clopen_minimum():
    line = interval(4)
    for h in powerset(line.space):
        inside = line.interior(h)
        if not inside:
            continue
        closed = line.closure(h)
        pieces = line.components(line.frontier(h))
        candidates = []
        for a in powerset(closed):
            if (closed & line.closure(a)) != a:
                continue
            if (closed & line.closure(closed - a)) != closed - a:
                continue
            candidates.append((a, sum(bool(r & a) for r in pieces)))
        for x in inside:
            minimum = min(t for a, t in candidates if x in a)
            for a, hits in candidates:
                if x in a and hits == minimum:
                    assert len(line.components(a)) == 1
                    assert x in line.interior(a)


def priority_cover():
    line = interval(2)
    opens = [s for s in powerset(line.space) if s == line.interior(s)]
    closed = {s: line.closure(s) for s in opens}
    cross = {(a, b): not (a & (closed[b] - b)) for a in opens for b in opens}
    for a, b, c, d in product(opens, repeat=4):
        left, right = (a, b), (c, d)
        if not all(cross[v, w] and cross[w, v] for v in left for w in right):
            continue
        first = (a - closed[c]) | (b - closed[c] - closed[d])
        second = c | (d - closed[a])
        assert first == line.interior(first)
        assert second == line.interior(second)
        assert not first & second
        assert first | second == a | b | c | d
        assert not line.frontier(first) & (a | b | c | d)
        for x in first | second:
            i = min(j for j in range(2) if x in left[j] or x in right[j])
            assert (x in second) == (x in right[i])

def grid():
    line = interval(2)
    u = line.cofaces[frozenset([1])]
    assert len(line.components(line.frontier(u))) == 2
    square = Cells(frozenset(product(a, b))
                   for a, b in product(line.space, repeat=2))
    box = frozenset(frozenset(product(a, b)) for a, b in product(u, repeat=2))
    boundary = square.frontier(box)
    expected = frozenset(frozenset(product(a, b))
                         for a, b in product(line.closure(u), repeat=2)
                         if a in line.frontier(u) or b in line.frontier(u))
    assert boundary == expected
    assert len(square.components(boundary)) == 1
    return square, box


def bouquet():
    square, box = grid()
    marker = frozenset([(0, 0)])
    center = frozenset([(1, 1)])
    free = square.space - box - {marker}
    assert square.cofaces[center] == box
    witness = None
    for extras in powerset(free):
        h = box | extras
        rim = square.frontier(h)
        assert rim and center not in rim
        assert len(square.components(rim)) >= 1
        if square.interior(h) != h and len(square.components(rim)) > 1:
            witness = h
    assert witness is not None

    def spoke(i, part):
        return frozenset(frozenset((0, v) if v == (1, 1) else (i, v) for v in face)
                         for face in part)

    for size in (1, 2, 3, 8):
        indices = range(1, size + 1)
        space = Cells(frozenset().union(*(spoke(i, square.space) for i in indices)))
        hub = frozenset([(0, (1, 1))])
        assert len(space.components(space.space)) == 1
        assert len(space.components(space.space - {hub})) == size
        for h in (box, witness, square.space - {marker}):
            joined = frozenset().union(*(spoke(i, h) for i in indices))
            expected = frozenset().union(*(spoke(i, square.frontier(h)) for i in indices))
            assert space.frontier(joined) == expected
            assert hub in space.interior(joined)
            assert len(space.components(expected)) >= size
            if h == box:
                assert len(space.components(expected)) == size


def star():
    for k in range(6):
        arms = [frozenset((i, j) for j in range(1, end + 1))
                for i in range(k) for end in (1, 2, 3)]
        possible = set()
        for family in powerset(arms):
            if all(a.isdisjoint(b) for a, b in combinations(family, 2)):
                possible.add(len(family))
        assert possible == set(range(k + 1))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks.")
    clopen_minimum()
    priority_cover()
    bouquet()
    star()
    print("Clopen partitions, priority covers, product frontiers, bouquets and stars passed.")
