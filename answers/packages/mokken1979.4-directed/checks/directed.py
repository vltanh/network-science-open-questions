"""Directed profile checks by graph and superset enumeration."""

from itertools import permutations


def distances(out, vertices):
    rows = {}
    for start in vertices:
        queue = [start]
        seen = {start: 0}
        for u in queue:
            for v in out[u]:
                if v in vertices and v not in seen:
                    seen[v] = seen[u]+1
                    queue.append(v)
        rows[start] = seen
    return rows


def diameter(rows, vertices):
    return max(rows[i].get(j, float("inf")) for i in vertices for j in vertices)


def admitted(m, n, a, d):
    return (1 <= n <= m and a <= n and d <= m and a <= d and
            (a == d or (2 <= a and 2*n < 3*a and m+2 <= d+a and m+3 <= 3*a)))


def small_graphs(size):
    edges = list(permutations(range(size), 2))
    sets = [frozenset(i for i in range(size) if mask >> i & 1)
            for mask in range(1, 1 << size)]
    above = {s: [t for t in sets if s < t] for s in sets}
    for mask in range(1 << len(edges)):
        out = [set() for _ in range(size)]
        for k, (i, j) in enumerate(edges):
            if mask >> k & 1:
                out[i].add(j)
        ambient = distances(out, sets[-1])
        a = {s: diameter(ambient, s) for s in sets}
        d = {s: diameter(distances(out, s), s) for s in sets}
        for s in sets:
            for n in range(1, size+1):
                clique = a[s] <= n and all(a[t] > n for t in above[s])
                if not clique:
                    continue
                for m in range(n, size+1):
                    club = d[s] <= m and all(d[t] > m for t in above[s])
                    if m == n:
                        assert club == (d[s] <= n)
                    if club:
                        assert admitted(m, n, a[s], d[s])
                        assert len(s) >= d[s] + 1


def cycle(d, a):
    core = set(range(d+1))
    out = [{(x+1) % (d+1)} for x in range(d+1)]
    paths = {}
    for x, y in permutations(range(d+1), 2):
        if (y-x) % (d+1) <= a:
            continue
        line = tuple(range(len(out), len(out)+a-1))
        paths[x, y] = line
        out[x].add(line[0])
        out.extend({j} for j in (*line[1:], y))
    return core, out, paths


def check_cycle(a, d, all_subsets):
    core, out, paths = cycle(d, a)
    vertices = set(range(len(out)))
    rows = distances(out, vertices)
    assert all(len(r) == len(out) for r in rows.values())
    assert all(i not in out[j] for i, row in enumerate(out) for j in row)
    assert diameter(distances(out, core), core) == d
    assert diameter(rows, core) == a
    for line in paths.values():
        for j, v in enumerate(line, 1):
            assert diameter(rows, core | {v}) == a+max(j, a-j)
    blocks = [{i} for i in vertices-core] if all_subsets else list(paths.values())
    best = float("inf")
    for mask in range(1, 1 << len(blocks)):
        s = core.copy()
        for j, block in enumerate(blocks):
            if mask >> j & 1:
                s.update(block)
        best = min(best, diameter(distances(out, s), s))
    assert best == min(d+a-1, 3*a-2)


def extremal_target():
    for a in range(2, 20):
        for d in range(a+1, 3*a-2):
            # Rotate the fixed start to zero. The largest distance behind
            # that start determines the target whose predecessor is tested.
            for far in range(d-a+1):
                pred = -far-1
                for offset in range(far+1):
                    assert (pred+offset) % (d+1) == d-far+offset >= a
            for n in range(a, 2*a+1):
                for m in range(max(n, d), d+a+2):
                    assert admitted(m, n, a, d) == (
                        n < a+(a+1)//2 and m < min(d+a-1, 3*a-2))
    for n in range(1, 128):
        assert admitted(n, n, n-(n-1)//3, n)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for order in range(1, 5):
        small_graphs(order)
    for pair in ((2, 3), (3, 4)):
        check_cycle(*pair, all_subsets=True)
    for pair in ((3, 5), (4, 5), (5, 6)):
        check_cycle(*pair, all_subsets=False)
    extremal_target()
    print("Directed profiles, maximality and extremal endpoints passed.")
