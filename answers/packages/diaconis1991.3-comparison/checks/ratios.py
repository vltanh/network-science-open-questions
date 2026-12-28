"""Exact comparisons for directed canonical paths, using only the standard library."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, pairwise, permutations, product


def edge(x, y):
    return min(x, y), max(x, y)


def measures(paths, mass):
    n = len(mass)
    assert set(paths) == set(permutations(range(n), 2))
    assert all(p > 0 for p in mass)
    arcs, columns = {}, {}
    weight, joint, work = {}, defaultdict(Counter), Counter()
    for (x, y), walk in paths.items():
        assert (x, y) == (walk[0], walk[-1])
        i = tuple(pairwise(walk))
        f = tuple(edge(a, b) for a, b in i)
        assert len(set(f)) == len(f)
        arcs[x, y], columns[x, y] = i, f
        p = weight[x, y] = mass[x] * mass[y]
        for arc in i:
            work[arc] += len(i) * p
            for col in f:
                joint[arc][col] += p
    cap = Counter()
    for arc, w in work.items():
        assert sum(joint[arc].values()) == w
        f = edge(*arc)
        cap[f] = max(cap[f], w)
    matrix = {i: Counter({f: F(c, cap[f]) for f, c in cols.items()})
              for i, cols in joint.items()}

    def compare(z):
        assert set(z) == set(cap) and min(z.values()) > 0 and max(z.values()) == 1
        resist = {f: z[f] / F(d) for f, d in cap.items()}
        first, second = Counter(), Counter()
        for q, route in arcs.items():
            for i in route:
                first[i] += weight[q] * sum(resist[f] for f in columns[q])
                second[i] += weight[q] * len(route) * resist[edge(*i)]
        assert max(second.values()) == 1
        for i, row in matrix.items():
            excess = sum(row.values()) - 1
            slack = sum(c * (1 - z[f]) for f, c in row.items())
            assert first[i] - 1 == excess - slack
        return max(first.values())

    return cap, matrix, compare


def direct(n):
    return dict(zip(permutations(range(n), 2), permutations(range(n), 2)))


def put_pair(paths, walk):
    paths[walk[0], walk[-1]] = walk
    paths[walk[-1], walk[0]] = walk[::-1]


def evaluate(paths, mass):
    cap, matrix, compare = measures(paths, mass)
    top = max(sum(row.values()) for row in matrix.values())
    peak = {f: max(row[f] for row in matrix.values()) for f in cap}
    low = min(peak.values())
    assert compare(dict.fromkeys(cap, 1)) == top
    assert compare({f: F(d, max(cap.values())) for f, d in cap.items()}) == 1
    assert (low < 1) == any(len(walk) > 2 for walk in paths.values())
    assert all(c <= 1 for row in matrix.values() for c in row.values())
    paired = all(paths[y, x] == route[::-1] for (x, y), route in paths.items())
    if paired:
        assert all(matrix[f][f] == peak[f] for f in cap)
        flat = all(cap[edge(*i)] == cap[f] for i, row in matrix.items() for f in row)
        assert (top == 1) == flat
    for f in cap:
        if peak[f] != low:
            continue
        def at(t):
            return compare({g: 1 if f == g else t for g in cap})
        eps = F(1, 100)
        assert low <= at(eps / (top + 1)) < low + eps
        blocked = any(row[f] == low and any(g != f for g in row)
                      for row in matrix.values())
        if blocked:
            assert at(eps) > low
        else:
            t = min([F(1)] + [(low - row[f]) / (sum(row.values()) - row[f])
                              for row in matrix.values()
                              if row[f] < low and sum(row.values()) > row[f]])
            assert at(t) == low
    return low, top


def small_cases():
    assert evaluate(direct(2), (3, 7)) == (1, 1)
    # Every ordered choice on a triangle, including asymmetric tables.
    for bits in product((0, 1), repeat=6):
        paths = direct(3)
        for (x, y), detour in zip(paths, bits):
            if detour:
                paths[x, y] = (x, 3 - x - y, y)
        for mass in [(1, 1, 1), (3, 2, 1), (1, 10, 100)]:
            evaluate(paths, mass)
    # The same route table admits either strict direction.
    line = direct(3)
    put_pair(line, (0, 1, 2))
    assert evaluate(line, (1, 1, 1)) == (F(2, 3), 1)
    assert evaluate(line, (1, 2, 3)) == (F(5, 8), F(9, 8))


def coherent(n):
    paths = direct(n)
    for x, y in combinations(range(1, n), 2):
        put_pair(paths, (x, 0, y))
    t = n**3
    mass = [t, t*t] + [1]*(n-2)
    cap, matrix, compare = measures(paths, mass)
    high = compare(dict.fromkeys(cap, 1))
    assert F(n, 2) - F(2*n, t) < high <= F(n, 2)
    assert max(map(len, matrix.values())) <= n - 1


def geodesics(m):
    x, u, v = (range(i*m, (i+1)*m) for i in range(3))
    a, b = 3*m, 3*m+1
    n = b+1
    paths = direct(n)
    for i, j in combinations(x, 2):
        put_pair(paths, (i, u[0], j))
    for i, j in combinations(u, 2):
        put_pair(paths, (i, a, j))
    for i, j in combinations(v, 2):
        put_pair(paths, (i, b, j))
    for i in x:
        put_pair(paths, (i, u[0], a))
        put_pair(paths, (i, u[0], a, b))
        for j, k in zip(u, v):
            put_pair(paths, (i, j, a, b, k))
    for j in u:
        put_pair(paths, (j, a, b))
        for k in v:
            put_pair(paths, (j, a, b, k))
    for k in v:
        put_pair(paths, (a, b, k))

    # Distance labels give independent geodesic certificates on all edges.
    adj = {p for p, walk in paths.items() if len(walk) == 2}
    for (i, j), walk in paths.items():
        assert all(p in adj for p in pairwise(walk))
    for i in range(n):
        d = [0 if i == j else len(paths[i, j]) - 1 for j in range(n)]
        assert all(abs(d[j] - d[k]) <= 1 for j, k in adj)
    t = m**3
    mass = [t]*m + [1]*m + [t]*m + [1, 1]
    cap, matrix, compare = measures(paths, mass)
    for i in x:
        for j in u[1:]:
            assert matrix[a, b][i, j] == F(t, 4*t+1)
    assert compare(dict.fromkeys(cap, 1)) >= m*(m-1) * F(t, 4*t+1)


def dense(m, paired, loop):
    assert m >= 5 and m % 2 == 1
    n = m + (1 if loop else 2)
    paths = direct(n)
    a, b = m, n-1
    for x in range(m):
        targets = [(x+j) % m for j in range(1, (m+1)//2 if paired else m)]
        for z, y in zip(targets, targets[1:] + targets[:1]):
            walk = (x, y, a, b, z)
            if paired:
                put_pair(paths, walk)
            else:
                paths[x, z] = walk
    cap, matrix, compare = measures(paths, [1]*n)
    per = F(1, 4) if paired and not loop else F(1, 2)
    assert all(matrix[a, b][f] == per for f in combinations(range(m), 2))
    q = {f: F(w, 4 * sum(cap.values())) for f, w in cap.items() if f[0] != f[1]}
    for x in range(n):
        q[x, x] = 1 - sum(w for f, w in q.items() if x in f and f != (x, x))
    assert min(q.values()) > 0
    norm = max(w / q[f] for f, w in cap.items())
    z = {f: w / (q[f] * norm) for f, w in cap.items()}
    assert compare(z) >= per*m*(m-1)/2


def longest(n, loops):
    # Hierholzer traversal after removing the parity correction.
    graph = {x: set(range(n)) - {x} for x in range(n)}
    remove = [(0, 1)] if n % 2 else [(j, j+1) for j in range(2, n, 2)]
    for i, j in remove:
        graph[i].remove(j)
        graph[j].remove(i)
    if loops:
        for i in range(n):
            graph[i].add(i)
    stack, reverse = [0], []
    while stack:
        i = stack[-1]
        if graph[i]:
            j = graph[i].pop()
            graph[j].discard(i)
            stack.append(j)
        else:
            reverse.append(stack.pop())
    path = tuple(reversed(reverse))
    length = n*(n-1)//2 - len(remove) + n*loops
    assert (path[0], path[-1], len(path)) == (0, 1, length+1)
    paths = direct(n)
    paths[0, 1] = path
    eps = F(1, n**6)
    mass = [1, 1] + [eps]*(n-2)
    cap, _, compare = measures(paths, mass)
    f = next(e for e in map(lambda e: edge(*e), pairwise(path))
             if e[0] != e[1] and (n == 2 or e != (0, 1)))
    q = dict.fromkeys(combinations(range(n), 2), eps**2)
    q[f] = eps**4
    for x in range(n):
        q[x, x] = mass[x] - sum(w for g, w in q.items() if x in g and g != (x, x))
    assert min(q.values()) > 0
    norm = max(w / q[g] for g, w in cap.items())
    high = 1 / compare({g: w / (q[g] * norm) for g, w in cap.items()})
    assert length - F(1, n) < high <= length


if __name__ == "__main__":
    small_cases()
    for size in range(2, 15):
        coherent(size)
        longest(size, False)
        longest(size, True)
    for size in (2, 3, 5, 8):
        geodesics(size)
    for size in (5, 7, 11, 13):
        dense(size, False, False)
        dense(size, True, False)
        dense(size, True, True)
    print("Exact load, ratio and extremal checks passed.")
