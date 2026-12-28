"""Exact dyadic arithmetic and exhaustive small output laws for RANCUBIC."""

from collections import Counter
from fractions import Fraction as Rat
from itertools import combinations
from math import ceil


def precision(n, tolerance):
    if n < 4 or n % 2 or tolerance <= 0:
        raise ValueError("Use an even order at least four and a positive tolerance")
    return 10 + (ceil(1 / min(Rat(1), tolerance)) - 1).bit_length() + 4 * (n - 1).bit_length()


def power(k):
    return Rat(2) ** k


def chop(x, bits):
    if bits is None or not x:
        return x
    e = x.numerator.bit_length() - x.denominator.bit_length()
    e -= x < power(e)
    quantum = power(e + 1 - bits)
    return (x // quantum) * quantum


def ticks(y, a, bits):
    return ceil(2**bits * a / y)


def grid():
    for bits in range(1, 7):
        q = 2**bits
        for y in [Rat(1), Rat(q - 1), Rat(q + 1, 8), Rat(1, 35)]:
            y = chop(y, bits)
            draws = [chop(y*t/q, bits) for t in range(q)]
            for a in {chop(y*t/(2*q), bits) for t in range(2*q + 1)}:
                assert sum(x < a for x in draws) == ticks(y, a, bits)


def prefixes(weights, bits):
    p = [Rat()]
    for weight in weights:
        p.append(chop(p[-1] + weight, bits))
    return p


def counts(n, bits=None):
    """Build the original count table and the cumulative B and C rows."""
    def scale(x, *factors):
        for a in factors:
            x = chop(x*a, bits)
        return x

    a, b, d = Counter(), Counter(), Counter({0: Rat(1)})
    rows = {}
    for j in range(4, n + 1):
        if j % 2:
            a[j] = scale(b[j-1], j, Rat(1, 2))
            continue
        factors = list(range(j, j-5, -1))
        w = [scale(a[j-1], j, (3*j-8)//2),
             scale(b[j-2], *factors[:2]),
             scale(d[j-4], *factors[:4], Rat(1, 2)),
             scale(a[j-5], *factors, Rat(1, 2)) if j >= 6 else Rat(),
             scale(b[j-4], *factors[:4], Rat(1, 2))]
        c = rows["C", j] = prefixes(w, bits)
        p = rows["B", j] = prefixes([c[-1], scale(a[j-3], *factors[:3]), w[1]], bits)
        b[j], d[j] = p[-1], scale(c[-1], Rat(1, 3*j))
    return rows, d


def chances(p, bits):
    if bits is None:
        return [(b-a)/p[-1] for a, b in zip(p, p[1:])]
    t = [ticks(p[-1], a, bits) for a in p]
    return [Rat(b-a, 2**bits) for a, b in zip(t, t[1:])]


def rows_check(n=256):
    exact, d = counts(n)
    assert [d[j] for j in (4, 6, 8, 10)] == [1, 70, 19355, 11180820]
    for j in range(4, n + 1, 2):
        c = exact["C", j]
        z = exact["B", j]
        assert z[2]-z[1] == c[5]-c[4] and z[3]-z[2] == c[2]-c[1]
        if j >= 6:
            scale = j*(j-1)*(j-2)*exact["B", j-2][-1]
            assert scale/2 <= z[-1] <= 2*scale
        for p in (c, z):
            assert all(x == 0 or x >= Rat(1, 48*j**3) for x in chances(p, None))
    for eps in (Rat(1), Rat(1, 10), Rat(1, 1000000)):
        bits = precision(n, eps)
        assert 1024*n**4 <= eps * 2**bits
        rounded, _ = counts(n, bits)
        for key, p in exact.items():
            q = rounded[key]
            for x, y in zip(p, q):
                assert (1-Rat(32*n, 2**bits))*x <= y <= x
            for a, b in zip(chances(p, None), chances(q, bits)):
                assert abs(a-b) <= Rat(160*n**3, 2**bits)*a
    return d


def choices(n, bits):
    return chances(list(map(Rat, range(n + 1))), bits)


def choose(labels, k, bits):
    """Exchange each selected label into its final slot, as in CHOOSE."""
    if k == 0:
        yield labels, Rat(1)
        return
    for j, p in enumerate(choices(len(labels), bits)):
        a = list(labels)
        a[j], a[-1] = a[-1], a[j]
        for rest, weight in choose(a[:-1], k-1, bits):
            yield rest + [a[-1]], weight*p


def base(labels, bits):
    for (neg, u, v, pos), p in choose(labels, 4, bits):
        yield [(neg, u), (neg, v), (u, v), (u, pos), (v, pos)], neg, pos, p


def c_graphs(n, bits):
    """At order six the positive branches are C1 and C2, each using B at four."""
    labels = list(range(n))
    if n == 4:
        yield from base(labels, bits)
        return
    assert n == 6
    p1, p2, *tail = chances(counts(n, bits)[0]["C", n], bits)
    assert not any(tail)
    for a, p in choose(labels, 2, bits):
        neg, pos = a[-2:]
        for edges, i, j, q in base(a[:-2], bits):
            for k, r in enumerate(choices(len(edges), bits)):
                u, v = edges[k]
                kept = edges[:k] + edges[k+1:]
                yield kept + [(i, neg), (j, neg), (u, pos), (v, pos)], neg, pos, p1*p*q*r
        u, v = a[-2:]
        for edges, neg, pos, q in base(a[:-2], bits):
            w, x = edges[-2][0], edges[-1][0]
            yield edges[:-2]+[(w, u), (x, v), (u, v), (u, pos), (v, pos)], neg, pos, p2*p*q


def law(n, bits):
    answer = Counter()
    for e, neg, pos, p in c_graphs(n, bits):
        graph = frozenset(tuple(sorted(a)) for a in e+[(neg, pos)])
        answer[graph] += p
    assert sum(answer.values()) == 1
    return answer


def output_check(n, eps):
    target = set()
    for edges in combinations(combinations(range(n), 2), 3*n//2):
        if all(sum(i in edge for edge in edges) == 3 for i in range(n)):
            target.add(frozenset(edges))
    exact = law(n, None)
    assert set(exact) == target and set(exact.values()) == {Rat(1, len(target))}
    bits = precision(n, eps)
    sample = law(n, bits)
    assert set(sample) == target
    error = max(abs(p*len(target)-1) for p in sample.values())
    assert error <= Rat(960*n**4, 2**bits) <= eps
    print(f"n={n}, F={bits}, maximum relative error {float(error):.8g}")


if __name__ == "__main__":
    grid()
    rows_check()
    for order in (4, 6):
        for tolerance in (Rat(2), Rat(1, 100)):
            output_check(order, tolerance)
    print("Binary words, count tables and graph laws passed.")
