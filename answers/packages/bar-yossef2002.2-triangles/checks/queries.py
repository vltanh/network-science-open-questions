"""Direct checks of graph counts, block queries and pairwise independent codes."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, isqrt


def bits(n):
    return product((0, 1), repeat=n)


def hits(x, w, y, z):
    return sum(x[i*w+j] == (y[i] ^ z[j]) for i, j in product(range(w), repeat=2))


def check_graph(g, w, s, n):
    p, u = g*w, g*w*s
    assert 8*u <= n <= 16*u and u >= 2
    tables = bits(p*p) if p <= 2 else [
        (0,)*(p*p), (1,)*(p*p), tuple(map(int, "1101001011110010"))
    ]
    base = range(4*p, 4*p+2*w)
    probes = range(base.stop, base.stop+p)
    expected = [2*p]* (2*w) + [p]*(4*p-2*w) + [w+p]*(2*w) + [4*w]*p
    expected = sorted([d*s for d in expected for _ in range(s)] + [0]*(n-probes.stop*s))

    def twins(edges):
        return sorted((s*i+a, s*j+b) for i, j in edges for a, b in product(range(s), repeat=2))

    for x in tables:
        prefix = [(2*i+b, 2*p+2*j+(b ^ x[i*p+j]))
                  for i, j, b in product(range(p), range(p), range(2))]
        prefix += list(product(base[:w], base[w:]))
        pre = twins(prefix)
        assert len(pre) == s*s*(2*p*p+w*w)
        for l, r, y, z in product(range(g), range(g), bits(w), bits(w)):
            chosen = [2*(l*w+i)+b for i, b in enumerate(y)]
            chosen += [2*(p+r*w+j)+c for j, c in enumerate(z)]
            post = twins(product(list(base)+chosen, probes))
            stream = pre + post
            m = len(stream)
            assert len(set(stream)) == m == s*s*(2*p*p+w*w+4*w*p)
            assert 128*m >= n*n
            graph = [[False]*n for _ in range(n)]
            for a, b in stream:
                assert a < b
                graph[a][b] = graph[b][a] = True
            assert sorted(map(sum, graph)) == expected
            counts = [0]*4
            for a, b, c in combinations(range(n), 3):
                counts[graph[a][b]+graph[b][c]+graph[c][a]] += 1
            t0, t1, t2, t3 = counts
            block = [x[(l*w+i)*p+r*w+j] for i, j in product(range(w), repeat=2)]
            assert t3 == s**3*p*(w*w + hits(block, w, y, z))
            assert t1 >= 2*u**3 and t2 >= u**3 and t3 > 0
            assert sum(counts) == comb(n, 3)
            assert t1+2*t2+3*t3 == m*(n-2)
            assert 3*g*g*t3 <= 2*(t1+t2+t3) <= 224*g*g*t3
            later = [set() for _ in range(n)]
            witnesses = 0
            for a, b in reversed(stream):
                witnesses += len(later[a] & later[b])
                later[a].add(b)
                later[b].add(a)
            assert witnesses == t3


def check_queries(w):
    n = w*w
    queries = list(product(bits(w), repeat=2))
    for a in bits(n):
        weight = 0
        for c in bits(n):
            h = sum(i != j for i, j in zip(a, c))
            value = F(5, 4)**n * F(64, 125)**h
            weight += value
            assert n-3*h <= n*value
            differences = [hits(a, w, y, z)-hits(c, w, y, z) for y, z in queries]
            assert sum(v*v for v in differences) == h*len(queries)
            assert sum(v**4 for v in differences) <= 9*h*h*len(queries)
            if 16*h > n:
                assert 10*sum(32*abs(v) > w for v in differences) >= len(queries)
        assert weight == 2**n * F(189, 200)**n


def check_rounding():
    for n, budget, e in product([32, 33, 63, 128, 511, 4096], [112, 447, 448, 1792, 10**9],
                                 [F(1, 4), F(1, 128), F(1, 256), F(1, 10000)]):
        g = min(isqrt(budget//112), n//8)
        w = max(1, min(1//(128*e), n//(8*g)))
        s = n//(8*g*w)
        u = g*w*s
        assert 8*u <= n <= 16*u and u >= 2 and 112*g*g <= budget
        assert (g*w)**2 * (256**2 * 448) >= min(n*n, budget/e**2)
        for h in range(1+w*w):
            for a in ((w*w+h)*(1-e), (w*w+h)*(1+e)):
                decoded = int(a >= F(3, 2)) if w == 1 else a-w*w
                assert 64*abs(h-decoded) <= w


def check_codes(q, r):
    for i, j in combinations(bits(r), 2):
        pairs = Counter()
        for t, b in product(bits(q+r-1), bits(q)):
            def code(x):
                return tuple((b[k] + sum(t[k-a+r-1]*v for a, v in enumerate(x))) % 2
                             for k in range(q))
            pairs[(code(i), code(j))] += 1
        assert len(pairs) == 2**(2*q)
        assert set(pairs.values()) == {2**(r-1)}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for shape in [(1, 1, 2, 32), (2, 1, 1, 17), (1, 2, 1, 16),
                  (1, 2, 2, 32), (2, 2, 1, 32)]:
        check_graph(*shape)
    for side in (1, 2):
        check_queries(side)
    check_rounding()
    check_codes(3, 2)
    check_codes(2, 3)
    print("Graph, decoder, moment, weight, rounding and sampling checks passed.")
