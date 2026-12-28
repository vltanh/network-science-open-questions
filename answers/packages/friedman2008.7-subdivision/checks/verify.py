"""Direct dart counts and exact polynomial checks for even half-loop replacements."""

from collections import Counter, defaultdict
from itertools import combinations_with_replacement, product


class Graph:
    def __init__(self):
        self.origin = []
        self.bar = []
        self.length = []

    def edge(self, x, y, length=1, fixed=False):
        e = len(self.bar)
        self.origin.append(x)
        self.length.append(length)
        self.bar.append(e if fixed else e+1)
        if fixed:
            assert x == y
        else:
            self.origin.append(y)
            self.length.append(length)
            self.bar.append(e)
        return e

    def turns(self):
        return [[j for j, x in enumerate(self.origin) if x == self.origin[k] and j != k]
                for k in self.bar]


def realize(g, switches):
    out = Graph()
    chains = {}
    for e, f in enumerate(g.bar):
        if f < e:
            continue
        flip = e in switches
        if f == e and not flip:
            assert g.length[e] == 1
            for i in (0, 1):
                x = g.origin[e], i
                chains[e, i] = [out.edge(x, x, fixed=True)]
            continue
        for i in ((0,) if e == f else (0, 1)):
            j = i ^ int(flip)
            vertices = [(g.origin[e], i)]
            vertices += [(e, i, t) for t in range(1, g.length[e])]
            vertices.append((g.origin[f], j))
            path = [out.edge(x, y) for x, y in zip(vertices, vertices[1:])]
            chains[e, i] = path
            chains[f, j] = [out.bar[k] for k in reversed(path)]
    assert sorted(j for c in chains.values() for j in c) == list(range(len(out.bar)))
    return out, chains


def transitions(g, first, horizon):
    nxt = g.turns()
    a = [Counter() for _ in range(horizon+1)]
    a[0][first] = 1
    for k in range(horizon):
        for e, value in a[k].items():
            end = k + g.length[e]
            if end <= horizon:
                for f in nxt[e]:
                    a[end][f] += value
    return a


def counts(g, switches, horizon):
    out, chains = realize(g, switches)
    assert all(length == 1 for length in out.length)
    for e in range(len(g.bar)):
        base = transitions(g, e, horizon)
        for i in (0, 1):
            first = chains[e, i][0]
            lifted = transitions(out, first, 2*horizon)
            for k, row in enumerate(base):
                for f in range(len(g.bar)):
                    assert row[f] == sum(lifted[k][chains[f, j][0]] for j in (0, 1))
                assert row[e]**2 <= 2*lifted[2*k][first]
            for inner in chains[e, i][1:]:
                returns = transitions(out, inner, horizon)
                assert all(returns[k][inner] == lifted[k][first] for k in range(horizon+1))


def examples():
    counts(Graph(), set(), 5)
    for x, y, z in product(range(1, 5), repeat=3):
        g = Graph()
        a = g.edge(0, 0, x, True)
        b = g.edge(0, 0, y, True)
        g.edge(0, 0, z)
        counts(g, {a, b}, 14)
        if x == 1:
            counts(g, {b}, 12)
    g = Graph()
    g.edge(0, 1, 2)
    g.edge(0, 1, 3)
    g.edge(1, 2, 1)
    g.edge(4, 5, 3)
    g.edge(3, 3, 1)
    a = g.edge(1, 1, 2, True)
    b = g.edge(0, 0, 4, True)
    counts(g, {a, b}, 15)
    g = Graph()
    e = g.edge(0, 0, 2, True)
    f = g.edge(0, 0, 1, True)
    out, paths = realize(g, {e})
    assert transitions(g, f, 3)[3][f] == 1
    assert transitions(out, paths[f, 0][0], 3)[3][paths[f, 0][0]] == 0
    print("Walk counts, return bounds and path offsets passed.")


def poly(terms):
    q = defaultdict(int)
    for power, value in terms:
        q[power] += value
    return {k: v for k, v in q.items() if v}


def three(a, b, c):
    return poly([(0, 1), (a+b, -1), (a+c, -1), (b+c, -1), (a+b+c, -2)])


def divisible(q, p):
    # Test P | (1+t)Q by division in Z[t].
    r = poly([(j+i, a) for j, a in q.items() for i in (0, 1)])
    m = max(p)
    while r:
        d = max(r)
        if d < m or r[d] % p[m]:
            return False
        k = r[d]//p[m]
        r = poly(list(r.items()) + [(j+d-m, -k*a) for j, a in p.items()])
    return True


def candidates(limit, a, b, length):
    odd = range(1, 2*limit, 2)
    for c, d, e in combinations_with_replacement(odd, 3):
        if c+d+e+3 <= 2*limit:
            yield ("detached tips", c, d, e), three(c, d, e)
    for c in odd:
        for e in range(1, limit-(c+1)//2+1):
            yield ("detached cycle", c, e), poly([(0, 1), (e, -1), (c+e, -2)])
        yield ("one tip", c), three(a, b, c)
    for p in range(limit):
        for e in range(1, limit-p+1):
            q = poly([(length, 1), (length+e, -1), (2*p+e, -2)])
            yield ("stem and cycle", p, e), q
        for c, d in combinations_with_replacement(odd, 2):
            if 2*p+c+d+2 <= 2*limit:
                q = poly([(length, 1), (length+c+d, -1),
                          (2*p+c, -1), (2*p+d, -1), (2*p+c+d, -2)])
                yield ("stem and tips", p, c, d), q


def optimal():
    for length in (2, 4, 6, 8):
        for n in (length+5, length+6):
            a, b, m = 2*n-1, 2*n+1, 2*n+1
            p = three(a, b, length)
            assert sum(c*(-1)**k for k, c in p.items()) == 0
            assert sum(-k*c*(-1)**k for k, c in p.items()) == 2*(a+b)
            assert 2*(2*m+length) < 5*a
            assert 2*(m+length) < 3*a
            hits = [shape for shape, q in candidates(m+length, a, b, length) if divisible(q, p)]
            assert hits == [("stem and tips", length, a, b)], hits
    print("The reduced shape search leaves exactly the two-copy construction.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    examples()
    optimal()
