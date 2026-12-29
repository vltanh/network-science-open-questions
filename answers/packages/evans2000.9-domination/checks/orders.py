"""Exact tests for equal-depth broadcast experiments. Run with Python 3.11+."""

from fractions import Fraction as F
from itertools import product

SIGNS = (-1, 1)
WORDS = tuple(product(SIGNS, repeat=4))
TYPES = ("A", "B")


def receive(u, v, t, length):
    p = (1 + u) / F(2)
    for _ in range(length):
        p = (p * (1+t) + (1-p) * (1-t)) / 2
    return p if v == 1 else 1-p


def law(kind, h, k, s, t):
    split = 3 if kind == "A" else 2
    probs = dict.fromkeys(WORDS, F(0))
    for u, v in product(SIGNS, repeat=2):
        weight = receive(s, u, t, k) * receive(s, v, t, k)
        for word in WORDS:
            p = weight
            for j, sign in enumerate(word):
                p *= receive(u if j < split else v, sign, t, h-k)
            probs[word] += p
    assert sum(probs.values()) == 1
    return probs


def state(kind, word):
    a, b, c, d = word
    if kind == "A":
        total = a+b+c
        sign = 1 if total > 0 else -1
        return 2 * (d != sign) + (abs(total) == 1), sign
    if a == b == c == d:
        return 0, a
    if (a == b) != (c == d):
        return 1, a if a == b else c
    return 2, a


def tables(x, y, w):
    return {
        "A": [(1+3*y+x*x*(3+y), 4*x*(1+y)), (3*(1-y)*(1+x*x), 6*x*(1-y)),
              (1+3*y-x*x*(3+y), 2*x*(1-y)), (3*(1-y)*(1-x*x), 0)],
        "B": [((1+w)**2+4*x*x, 4*x*(1+w)), (4*(1-w*w), 8*x*(1-w)),
              ((1+w)**2-4*x*x+2*(1-w)**2, 0)],
    }


def check_compression(kind, table, laws):
    for i, (m, d) in enumerate(table):
        for u in SIGNS:
            group = [z for z in WORDS if state(kind, z) == (i, u)]
            for s in SIGNS:
                p = (m+s*u*d)/16
                q = (m-s*u*d)/16
                assert sum(laws[s][z] for z in group) == p
                assert all(laws[s][z] * q == laws[-s][z] * p for z in group)


def channel(y, w, A, B):
    g = max(F(0), 1+y-2*w)
    p = 2*(w-y)/(3*(1-y))
    q = (4*(1-w)-g)/(3*(1-y))
    r = g/(1-y)
    R = [(1, 0, 0), (p, q, 0), (0, r, 0), (0, 0, 0)]
    delta = [m-sum(a*row[j] for (a, _), row in zip(A, R)) for j, (m, _) in enumerate(B)]
    assert min(delta) >= 0 and sum(delta) > 0
    K = {}
    for i, row in enumerate(R):
        for u in SIGNS:
            K[i, u] = {(j, v): row[j]*(u == v)+(1-sum(row))*d/(2*sum(delta))
                       for j, d in enumerate(delta) for v in SIGNS}
            assert sum(K[i, u].values()) == 1 and min(K[i, u].values()) >= 0
    return K


def check_channel(K, A, B):
    mass = {z: B[-1][z]+B[1][z] for z in WORDS}
    group_mass = {state("B", z): F(0) for z in WORDS}
    for z in WORDS:
        group_mass[state("B", z)] += mass[z]
    for s in SIGNS:
        for z in WORDS:
            j = state("B", z)
            p = sum(A[s][u]*K[state("A", u)][j] for u in WORDS)
            assert p * mass[z] == B[s][z] * group_mass[j]


def gain(laws, p, q):
    return sum(max(F(0), (p-q)*laws[1][z]-(p+q)*laws[-1][z]) for z in WORDS)


def trial(h, a, b, t):
    x, y, w = t**h, t**(2*(h-a)), t**(2*(h-b))
    tab = tables(x, y, w)
    laws = {}
    for kind, k in zip(TYPES, (a, b)):
        laws[kind] = {s: law(kind, h, k, s, t) for s in SIGNS}
        check_compression(kind, tab[kind], laws[kind])
    A, B = laws["A"], laws["B"]
    if t in (0, 1):
        assert A == B
        return
    assert gain(A, 1+y, 2*x) > gain(B, 1+y, 2*x)
    if 2*b >= h+a:
        check_channel(channel(y, w, tab["A"], tab["B"]), A, B)
    elif t == F(1, 2):
        assert gain(A, 1+x*x, 2*x) < gain(B, 1+x*x, 2*x)


def check_path_events():
    for q, r in product((F(0), F(1, 2), F(1)), repeat=2):
        def m(k):
            return (q**k+r**k)/2
        assert m(2)**2 <= m(1)*m(3)
        if q == 1 and r == F(1, 2):
            assert m(2)**2 == F(25, 64) and m(1)*m(3) == F(27, 64)


if __name__ == "__main__":
    check_path_events()
    for depth in range(2, 7):
        for a0 in range(1, depth):
            for b0 in range(a0, depth):
                for t0 in map(F, ("0", "1/11", "1/2", "3/4", "99/100", "1")):
                    trial(depth, a0, b0, t0)
    print("Exact leaf laws, channel, decision and path checks passed.")
