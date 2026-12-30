"""Exhaustive incidence and mark tests on finite cycle and path neighborhoods."""

from collections import defaultdict
from itertools import combinations, product


def neighborhood(d, q, depth):
    """Vertex labels record the path, the position and a branch address."""
    vertices = [(a, j, ()) for a in range(2) for j in range(q)]
    predecessor, successor, b = ((-k, -k, ()) for k in range(1, 4))
    edges = {b: (predecessor, (1, 0, ()))}
    for a, j, path in vertices:
        v = (a, j, path)
        if path:
            edges[v] = ((a, j, path[:-1]), v)
        elif j+1 < q:
            edges[v] = (v, (a, j+1, ()))
        else:
            edges[v] = (v, successor if a else (0, 0, ()))
        if len(path) < depth+1:
            vertices.extend((a, j, path+(i,)) for i in range(d-1-int(not path)))
    opened = dict(edges)
    last = (0, q-1, ())
    opened[last] = (last, (1, 0, ()))
    opened[b] = (predecessor, (0, 0, ()))
    return edges, opened


def cut(turn):
    (a, j, path), sites = turn
    return j-1 if j > 0 and j % 2 and not path and (a, j-1, ()) in sites else None


def level(turn):
    return len(turn[0][2])


def interactions(edges, d, q, opened):
    star = defaultdict(set)
    for e, (u, v) in edges.items():
        star[u].add(e)
        star[v].add(e)
    assert all(len(s) in (1, d) for s in star.values())

    def turn(v, i, j):
        return v, frozenset((i, j))

    types = {(turn(v, i, j),) for v in star for i, j in combinations(star[v], 2)}
    for e, (v, w) in edges.items():
        for i, j in product(star[v]-{e}, star[w]-{e}):
            types.add((turn(v, i, e), turn(w, e, j)))
    block = {e: (a*q+j)//2 for a in range(2) for j in range(0, q, 2)
             for e in star[a, j, ()]}
    assert len(block) == d*q
    jumps = set()

    for word in types:
        cuts = [(cut(t), t[0][0]) for t in word if cut(t) is not None]
        if not cuts:
            continue
        assert len(cuts) == 1
        j, a = cuts[0]
        start = (a*q+j)//2
        outer = word[0][1] if len(word) == 1 else word[0][1] ^ word[1][1]
        assert len(outer) == 2
        x, y = sorted(block.get(e, q) for e in outer)
        assert start in (x, y)
        end = x+y-start
        assert end == q or end == (0 if not opened and start == q//2-1 else start+1)
        if a == 0 and len(word) == 2 and outer == {(0, j, ()), (0, (j+2) % q, ())}:
            jumps.add(j)
    assert jumps == set(range(0, q-2*int(opened), 2))
    return {frozenset(word) for word in types}


def test(d, q, depth):
    closed, opened = neighborhood(d, q, depth)
    first = interactions(closed, d, q, False)
    second = interactions(opened, d, q, True)
    for j in range(0, q, 2):
        for h in {1, depth}:
            def exchange(v, limit):
                a, pos, path = v
                if a >= 0 and pos <= j and len(path) <= limit:
                    return (a ^ 1, pos, path)
                return v

            def transport(turn):
                v, sites = turn
                target = (exchange(v, h-1), frozenset(exchange(e, h) for e in sites))
                assert cut(turn) == cut(target)
                assert level(turn) == level(target)
                return target

            def safe(word):
                return all(cut(t) != j and level(t) != h for t in word)

            remaining = {word for word in second if safe(word)}
            for word in first:
                if safe(word):
                    image = frozenset(map(transport, word))
                    assert frozenset(map(transport, image)) == word
                    remaining.remove(image)
            assert not remaining


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    for degree in (2, 3, 4):
        for size in (4, 6, 8):
            test(degree, size, 5 if degree < 4 else 3)
    print("Boundary incidences, transport, tags and outer-pair directions passed.")
