"""Finite geometry, graph obstructions and record enumeration for the tetrahedral curve."""

from itertools import combinations, permutations, product
from math import perm, prod


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def edge(x, y):
    return tuple(sorted((x, y)))


def move(point, i, step=1):
    return tuple(x + step * (i == j) for j, x in enumerate(point))


def cells(k):
    """Lower corners in barycentric coordinates with denominator 2**k."""
    for word in product(range(4), repeat=k):
        point = (0, 0, 0, 0)
        for j, i in enumerate(word):
            point = move(point, i, 1 << (k - 1 - j))
        yield point


def ports(point):
    return [move(point, i) for i in range(4)]


def skeleton(k):
    return {edge(x, y) for point in cells(k) for x, y in combinations(ports(point), 2)}


def midpoint(x, y):
    z = tuple(a + b for a, b in zip(x, y))
    check(all(t % 2 == 0 for t in z), "midpoint outside the chosen grid")
    return tuple(t // 2 for t in z)


def geometry():
    for k in range(5):
        offsets = set(cells(k))
        check(len(offsets) == 4**k, "word collision")
        check(all(sum(p) == 2**k - 1 for p in offsets), "offset sum")
        for x, y in combinations(offsets, 2):
            required = tuple(map(max, x, y))
            if sum(required) <= 2**k:
                check(sum(required) == 2**k, "overlap of positive diameter")
                check(required in ports(x) and required in ports(y), "intersection off ports")
        if k:
            edges = skeleton(k)
            for a, b in skeleton(k - 1):
                x, y = (tuple(2 * t for t in p) for p in (a, b))
                z = midpoint(x, y)
                check(edge(x, z) in edges and edge(z, y) in edges, "subdivision")


def k5():
    first = [move((2, 0, 0, 0), i, 2) for i in range(4)]
    marks = {(i, j): midpoint(first[i], first[j]) for i, j in combinations(range(4), 2)}
    missing = marks.pop((2, 3))
    exterior = (0, 2, 0, 2)
    occupied = set(marks.values())
    edges = skeleton(2)
    for a, b in combinations(marks, 2):
        if set(a).intersection(b):
            inside = []
        elif a == (0, 2):
            inside = [missing]
        else:
            x, y = first[3], first[1]
            inside = [x, midpoint(x, exterior), exterior, midpoint(exterior, y), y]
        check(len(set(inside)) == len(inside) and occupied.isdisjoint(inside), "path overlap")
        path = [marks[a], *inside, marks[b]]
        check(all(edge(x, y) in edges for x, y in zip(path, path[1:])), "nonedge")
        occupied.update(inside)


def routable(marks, positions):
    """Route disjoint pairs in the line graph of K5 through unmarked vertices."""
    def adjacent(x, y):
        return bool(set(x).intersection(y))

    def extend(todo, free):
        if not todo:
            return True
        (x, y), *rest = todo
        for n in range(1, len(free) - len(rest) + 1):
            for detour in permutations(free, n):
                path = (x, *detour, y)
                if all(adjacent(a, b) for a, b in zip(path, path[1:])):
                    if extend(rest, free.difference(detour)):
                        return True
        return False

    requests = [(a, b) for a, b in combinations(marks, 2) if not adjacent(a, b)]
    return extend(requests, set(positions).difference(marks))


def records():
    bits = {}
    for q in range(1, 5):
        bits[q] = sum("11" not in "".join(word) for word in product("01", repeat=q + 1))
    check(list(bits.values()) == [3, 5, 8, 13], "bit strings")
    for a, bound in enumerate([1, 576, 2580, 3888, 1944]):
        total = sum(perm(4, sum(sizes)) * prod(bits[q] for q in sizes)
                    for sizes in product(bits, repeat=a) if sum(sizes) <= 4)
        check(total == bound and total < 4000, "record bound")


def split_grid():
    n = 11
    rows = [set() for _ in range(n)]
    cols = [set() for _ in range(n)]
    for i, j in product(range(n), repeat=2):
        x, y = (i, j, 0), (i, j, 1)
        rows[i].add(edge(x, y))
        cols[j].add(edge(x, y))
        if i:
            cols[j].add(edge(x, (i - 1, j, 1)))
        if j + 1 < n:
            rows[i].add(edge(x, (i, j + 1, 1)))
    edges = set.union(*rows, *cols)
    vertices = {x for e in edges for x in e}
    check(max(sum(x in e for e in edges) for x in vertices) == 3, "degree")
    for family in (rows, cols):
        seen = set()
        for line in family:
            nodes = {x for e in line for x in e}
            check(seen.isdisjoint(nodes), "intersection in one family")
            seen.update(nodes)
            reached = {min(nodes)}
            while True:
                more = {x for e in line if not reached.isdisjoint(e) for x in e}
                if not more.difference(reached):
                    break
                reached.update(more)
            check(reached == nodes, "disconnected line")
    check(all(len(r & c) == 1 for r in rows for c in cols), "missing intersection")


if __name__ == "__main__":
    geometry()
    records()
    split_grid()
    k5()
    pairs = list(combinations(range(5), 2))
    check(any(routable(s, pairs) for s in combinations(pairs, 5)), "routing for K5")
    check(not any(routable(s, pairs) for s in combinations(pairs, 6)), "routing for K6")
    print("Dyadic cells, record bounds, split grid, K5 paths and K6 obstruction pass.")
