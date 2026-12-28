"""Exact finite checks for stopping, currents and directed path bounds."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product


def matrix(n, entry):
    return [[F(entry(i, j)) for j in range(n)] for i in range(n)]


def inverse(a):
    n = len(a)
    identity = matrix(n, lambda i, j: i == j)
    rows = [list(x) + y for x, y in zip(a, identity)]
    for j in range(n):
        k = next(i for i in range(j, n) if rows[i][j])
        rows[k], rows[j] = rows[j], rows[k]
        rows[j] = [x / rows[j][j] for x in rows[j]]
        for i, row in enumerate(rows):
            if i != j and row[j]:
                rows[i] = [x - row[j]*y for x, y in zip(row, rows[j])]
    return [row[n:] for row in rows]


def advance(v, p):
    return [sum(x*y for x, y in zip(v, col)) for col in zip(*p)]


def check_stopping(p, pi, starts, rows):
    n = len(p)
    w = [-min(col) for col in zip(*rows)]
    mu = [x-y+z for x, y, z in zip(pi, w, advance(w, p))]
    assert min(mu) >= 0 and sum(mu) == 1
    for start, row in zip(starts, rows):
        v = [x+y for x, y in zip(row, w)]
        assert min(v) >= 0 and sum(v) == sum(w)
        # Recover occupations and terminal mass from the transient kernel.
        go = [x/(x+y) if x+y else F(0) for x, y in zip(v, mu)]
        killed = matrix(n, lambda i, j: (i == j) - go[i]*p[i][j])
        hits = advance(start, inverse(killed))
        assert [x*y for x, y in zip(go, hits)] == v
        assert [(1-x)*y for x, y in zip(go, hits)] == mu
    return sum(w)


class Chain:
    def __init__(self, q):
        self.n = n = len(q)
        self.states = s = range(n)
        self.edges = [(i, j) for i, j in product(s, repeat=2) if i != j and q[i][j]]
        self.q = q
        self.pi = pi = list(map(sum, q))
        assert sum(pi) == 1 and min(pi) > 0
        assert all(q[i][j] == q[j][i] >= 0 for i, j in product(s, repeat=2))
        self.p = p = matrix(n, lambda i, j: q[i][j]/pi[i])
        inv = inverse(matrix(n, lambda i, j: (i == j) - p[i][j] + pi[j]))
        self.z = z = matrix(n, lambda i, j: inv[i][j] - pi[j])
        self.trace = sum(z[i][i] for i in s)
        self.b = matrix(n, lambda i, j: sum(abs(x-y) for x, y in zip(z[i], z[j]))/2)
        times = [max(-z[i][j]/pi[j] for j in s) for i in s]
        self.reset = sum(x*t for x, t in zip(pi, times))
        assert max(map(max, self.b)) <= self.reset <= max(times) <= self.trace

    def occupations(self):
        n, s = self.n, self.states
        points = matrix(n, lambda i, j: i == j)

        def check(starts):
            return check_stopping(self.p, self.pi, starts,
                                  [advance(row, self.z) for row in starts])

        assert check(points) == self.reset
        assert check([self.pi]) == 0
        for i, j in combinations_with_replacement(s, 2):
            assert check([points[i], points[j]]) == self.b[i][j]
        mixtures = [[(x+y)/2 for x, y in zip(pi, self.pi)] for pi in points]
        assert check(mixtures) == self.reset/2
        currents = defaultdict(F)
        for i in s:
            net = [F(0)]*n
            for x, y in self.edges:
                a = self.q[x][y] * max(self.z[x][i]-self.z[y][i], 0)
                currents[x, y] += a
                net[x] += a
                net[y] -= a
            assert net == [self.pi[i]*((x == i) - self.pi[x]) for x in s]
        for x, y in self.edges:
            assert currents[x, y] == self.q[x][y]*self.b[x][y]

    def metric(self, d, tau=None):
        s, q, pi, b = self.states, self.q, self.pi, self.b
        if tau is None:
            tau = max(map(max, b))
        first = sum(pi[i]*pi[j]*d[i][j] for i, j in product(s, repeat=2))
        second = sum(pi[i]*pi[j]*d[i][j]**2 for i, j in product(s, repeat=2))
        mass = sum(q[i][j]*b[i][j]*d[i][j] for i, j in self.edges)
        cost = sum(q[i][j]*b[i][j]**2 for i, j in self.edges)
        energy = sum(q[i][j]*d[i][j]**2 for i, j in self.edges)
        assert first <= mass and mass**2 <= cost*energy
        assert second-first**2 <= tau*energy
        return first, second, mass

    def coalescence(self):
        # Independent until first meeting. Skip periodic chains.
        if not any(self.p[i][i] for i in self.states):
            return
        off = list(product(self.states, repeat=2))
        off = [(i, j) for i, j in off if i != j]
        transient = matrix(len(off), lambda a, b: (a == b)
                           - self.p[off[a][0]][off[b][0]]*self.p[off[a][1]][off[b][1]])
        for (i, j), v in zip(off, inverse(transient)):
            assert sum(v) >= self.b[i][j]
            for k in self.states:
                assert sum(t*((x == k)-(y == k)) for (x, y), t in zip(off, v)) == (
                    self.z[i][k]-self.z[j][k])

    def routes(self):
        # Shortest resistance paths with simultaneous reversed choices.
        n, s, q = self.n, self.states, self.q
        next_step = [[None]*n for _ in s]
        d = matrix(n, lambda i, j: 0)
        for i, j in self.edges:
            d[i][j] = 1/q[i][j]
            next_step[i][j] = j
        for k, i, j in product(s, repeat=3):
            if len({i, j, k}) == 3 and d[i][k] and d[k][j]:
                via = d[i][k] + d[k][j]
                if not d[i][j] or via < d[i][j]:
                    d[i][j] = via
                    next_step[i][j] = next_step[i][k]
        ds, lengths = defaultdict(F), defaultdict(F)
        for i, j in combinations(s, 2):
            path = [i]
            while path[-1] != j:
                path.append(next_step[path[-1]][j])
                assert len(path) <= n
            assert sum(1/q[x][y] for x, y in zip(path, path[1:])) == d[i][j]
            for x, y in zip(path, path[1:]):
                for u, v in ((x, y), (y, x)):
                    ds[u, v] += self.pi[i]*self.pi[j]*d[i][j]
                    lengths[u, v] += self.pi[i]*self.pi[j]*(len(path)-1)/q[u][v]
        a, b = max(ds.values()), max(lengths.values())
        first, _, mass = self.metric(d)
        assert a <= first/2 <= mass/2 <= n*(n-1)*self.reset/2
        assert b <= (n-1)*a
        return a, b


def tiny():
    cases = [(0, 1, 0), (0, 4, 1), (3, 1, 2)]
    for a, b, c in cases:
        x = Chain(matrix(2, lambda i, j: F(((a, b), (b, c))[i][j], a+2*b+c)))
        x.occupations()
        x.coalescence()
        assert x.routes() == (x.reset, x.reset)
    for labels in product(range(3), repeat=3):
        if labels.count(0) > 1:
            continue
        for loops in ((0, 0, 0), (1, 0, 3)):
            weights = dict(zip(combinations(range(3), 2), labels))
            mass = 2*sum(labels)+sum(loops)
            x = Chain(matrix(3, lambda i, j: F(loops[i] if i == j else
                                              weights[min(i, j), max(i, j)], mass)))
            x.occupations()
            x.coalescence()
            x.routes()
            for a, b, c in product(range(3), repeat=3):
                if 2*max(a, b, c) <= a+b+c:
                    x.metric(((0, a, b), (a, 0, c), (b, c, 0)))


def rare():
    for eps in (F(1, 2), F(1, 10), F(1, 10000)):
        pi = [eps, 1-eps]
        x = Chain(matrix(2, lambda i, j: pi[i]*pi[j]))
        assert x.reset == 1
        assert x.routes() == (1, 1)
        assert x.metric(((0, 1), (1, 0)), tau=1)[1] == 2*eps*(1-eps)


def matrix_walk():
    # Two by two matrices over F_2, encoded in row-major bit order.
    def outer(u, v):
        return sum(((u >> i) & (v >> j) & 1) << (2*i+j)
                   for i, j in product(range(2), repeat=2))

    increments = Counter(outer(u, v) for u, v in product(range(4), repeat=2))
    rank = [0 if not i else 1 if i in increments else 2 for i in range(16)]
    x = Chain(matrix(16, lambda i, j: F(increments[i ^ j], 256)))
    assert x.reset == F(10, 3)
    d = matrix(16, lambda i, j: rank[i ^ j])
    first, second, mass = x.metric(d, tau=2)
    assert first == mass and second == F(33, 16)
    assert all(x.b[i][j] == first/F(9, 16) for i, j in x.edges)
    # Conditional on the spanning vectors, every endpoint is uniform.
    for t in (2, 3):
        for us in product(range(4), repeat=t):
            if len(set(us)-{0}) != 2 or len(set(us[:-1])-{0}) != 1:
                continue
            outcomes = {}
            for vs in product(range(4), repeat=t):
                end = 0
                for u, v in zip(us, vs):
                    end ^= outer(u, v)
                outcomes[vs] = end
            assert Counter(outcomes.values()) == Counter({i: 4**(t-2) for i in range(16)})
            shifts = {i: vs for vs, i in outcomes.items()}
            for i, shift in shifts.items():
                for vs, end in outcomes.items():
                    moved = tuple(x ^ y for x, y in zip(vs, shift))
                    assert i ^ outcomes[moved] == end


def layers(n):
    h = n-2
    m = r = h//4
    t = h-3*m
    c, delta = F(1, 8*h), F(1, 8*h**3)
    q = matrix(n, lambda i, j: 0)
    for i in range(r):
        q[i][i+1] = q[i+1][i] = c
    for i in range(t):
        q[-1-i][-2-i] = q[-2-i][-1-i] = c
    left = range(r+1, r+1+m)
    right = range(r+1+m, r+1+2*m)
    for i in left:
        q[r][i] = q[i][r] = c/m
        for j in right:
            q[i][j] = q[j][i] = delta/m**2
    for j in right:
        q[-1-t][j] = q[j][-1-t] = c/m
    for i in range(n):
        p = F(1, 4 if i in (0, n-1) else 2*h)
        q[i][i] = p - sum(q[i])
        assert q[i][i] >= p/2
    x = Chain(q)
    a, b = x.routes()
    assert x.trace <= 3/delta
    assert a >= m*m/(16*delta) and b >= (r+t+3)*m*m/(16*delta)


def bias(n):
    eps = F(1, 10**5)
    left, right = 1-3*eps-eps**2, eps**2
    w = [(right/left)**i for i in range(n)]
    pi = [v/sum(w) for v in w]
    q = matrix(n, lambda i, j: 0)
    for i in range(n-1):
        q[i][i+1] = q[i+1][i] = right*pi[i]
    for i in range(n):
        q[i][i] = pi[i]-sum(q[i])
    x = Chain(q)
    x.occupations()
    assert n-1-F(1, 100) < x.reset < n-1+F(1, 100)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    tiny()
    rare()
    matrix_walk()
    for size in range(6, 23):
        layers(size)
    for size in range(2, 7):
        bias(size)
    print("Exact stopping laws, currents, path costs and examples passed.")
