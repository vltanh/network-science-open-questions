"""Exercise ordered likelihood ratios by exact forward probability updates."""

from fractions import Fraction as F
from itertools import product


def gaps(q):
    return tuple(x-y for x, y in zip(q, q[1:]))


def step(P, q):
    p = tuple(sum(x*y for x, y in zip(q, col)) for col in zip(*P))
    assert min(p) >= 0 and sum(p) == 1
    return p


def three(r, s, t):
    return ((1-r-s, r, s), (r, 1-r-t, t), (s, t, 1-s-t))


def small_chains():
    half = F(1, 2)
    path = three(F(1, 4), F(0), F(3, 5))
    K = three(F(1, 5), F(1, 10), half)
    p = (half, half, 0)
    for P, g in ((path, -F(1, 10)), (K, -F(1, 20))):
        assert gaps(step(P, p))[-1] == g
        q = (1, 0, 0)
        for n in range(1, 81):
            q = step(P, q)
            assert min(gaps(q)) >= 0
            if P == K or n > 1:
                assert min(gaps(q)) > 0
    tie = three(F(1, 5), F(1, 5), F(1, 10))
    assert min(tie[i][i] for i in range(3)) >= half
    assert gaps(step(tie, p))[0] == -F(1, 20)
    q = (1, 0, 0)
    for n in range(1, 16):
        q = step(tie, q)
        assert gaps(q) == (F(2, 5)**n, 0)


def classify():
    # Integer symmetric conductances include nonuniform stationary weights.
    seen = set()
    for x, y, z, r, s, t in product(range(1, 4), repeat=6):
        conductance = ((x, r, s), (r, y, t), (s, t, z))
        weights = tuple(map(sum, conductance))
        P = tuple(tuple(F(e, sum(row)) for e in row) for row in conductance)
        a, c = gaps(tuple(row[0] for row in P))
        b, d = gaps(tuple(-row[2] for row in P))
        assert b >= 0 or c <= 0 or a < d
        weak = a >= 0 and (c == 0 or (c > 0 and b >= 0 and a+d >= 0))
        strict = a > 0 and c > 0 and b >= 0 and a+d > 0
        if strict and d >= 0:
            assert min(a, b, c, d) >= 0
        q = (1, 0, 0)
        lower = 1
        for _ in range(18):
            q = step(P, q)
            # Dividing by unnormalized weights scales the ratios uniformly.
            lower = min(lower, *gaps(tuple(e/w for e, w in zip(q, weights))))
        assert weak == (lower >= 0) and strict == (lower > 0)
        for key, ok in (("tie", c == 0 and weak and b < 0),
                        ("zero trace", c > 0 and a+d == 0 and weak),
                        ("zero d", d == 0 and strict),
                        ("escape", b < 0 and c > 0 and a > 0),
                        ("strict", strict and d < 0)):
            if ok:
                seen.add(key)
    assert len(seen) == 5, seen


v = (3, 1, -1, -3)
w = (0, 1, -2, 1)


def kernel(t, m):
    def entry(i, j):
        return F(i == j, 2) + F(1, 8) + t*(v[i]*v[j] + m*w[i]*w[j])
    P = tuple(tuple(entry(i, j) for j in range(4)) for i in range(4))
    assert all(sum(row) == 1 and row[i] > F(1, 2) for i, row in enumerate(P))
    assert P == tuple(zip(*P))
    return P


def lazy():
    assert kernel(F(1, 72), 3)[0][3] == 0
    assert kernel(F(1, 71), 3)[0][3] < 0
    for t in (F(1, 73), F(1, 200), F(1, 1000000)):
        P = kernel(t, 3)
        assert min(map(min, P)) > 0
        p = (F(1, 2), F(1, 2), 0, 0)
        assert gaps(step(P, p))[-1] == -t/2
        for q in ((1, 0, 0, 0), tuple(F(a, 10) for a in (4, 3, 2, 1))):
            for _ in range(30):
                q = step(P, q)
                assert min(gaps(q)) > 0


def delay():
    Q = kernel(F(1, 200), 4)
    assert min(map(min, Q)) > 0
    h, x, y = F(1, 2), F(3, 5), F(31, 50)

    def ratio(n):
        return (y**n-h**n)/(x**n-h**n)

    for N in (1, 2, 11, 80):
        theta = (ratio(N)+ratio(N+1))/2
        s = 3/(2+5*theta)
        assert 0 < s < h
        q = (1-s, s, 0, 0)
        p = q
        margins = []
        for n in range(1, N+2):
            p = step(Q, p)
            u = (3-2*s)*(x**n-h**n)/10
            z = s*(y**n-h**n)/6
            assert gaps(p) == (h**n*(1-2*s)+u-z, h**n*s+u+3*z, u-3*z)
            margins.append(min(gaps(p)) if n <= N else -gaps(p)[-1])
        assert min(margins) > 0
        eps = min(margins)/4
        p = tuple((1-eps)*a + eps*F(b, 10) for a, b in zip(q, (4, 3, 2, 1)))
        assert min(p) > 0 and min(gaps(p)) > 0
        for _ in range(N):
            p = step(Q, p)
            assert min(gaps(p)) > 0
        assert gaps(step(Q, p))[-1] < 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    small_chains()
    classify()
    lazy()
    delay()
    print("Exact transition checks passed.")
