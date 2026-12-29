"""Small exact checks for the search, certificate and tilted edge laws."""
from collections import Counter
from fractions import Fraction
from heapq import heappop, heappush
from itertools import combinations, product
from math import ceil, comb, log2, sqrt
from random import Random


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def matvec(a, x):
    return tuple(dot(row, x) for row in a)


def mul(a, b):
    cols = list(zip(*b))
    return tuple(tuple(dot(row, col) for col in cols) for row in a)


def power(a, k):
    if k == 1:
        return a
    b = power(a, k//2)
    return mul(b, b) if k % 2 == 0 else mul(mul(b, b), a)


def balanced(n):
    for left in combinations(range(n), n//2):
        yield tuple(1 if i in left else -1 for i in range(n))


def rounding(v):
    high = sorted(range(len(v)), key=lambda i: -v[i])[:len(v)//2]
    return tuple(1 if i in high else -1 for i in range(len(v)))


def dist(x, y):
    return (len(x)-abs(dot(x, y)))//2


def projection(a, x=None):
    # Clear n^2 in the two-sided projection.
    n = len(a)
    x = x or (0,)*n
    p = [[n*(i == j)-1-x[i]*x[j] for j in range(n)] for i in range(n)]
    return mul(mul(p, a), p)


def fast(a):
    n = len(a)
    k = ceil(4*log2(n))
    v = max(zip(*power(projection(a), k)), key=lambda w: dot(w, w))
    if not any(v):
        return None
    x = rounding(v)
    for _ in range(k):
        x = rounding(matvec(a, x))
    margin = min(i*j for i, j in zip(x, matvec(a, x)))
    if margin <= 0:
        return None
    trace = sum(dot(r, r) for r in power(projection(a, x), k))
    if trace < (n*n*margin)**(2*k):
        return x
    return None


def best(prefix, x, terms, r, t):
    """Use integer low-rank terms (coefficient, column) and the full residual."""
    n = len(x)
    rx = matvec(r, x)
    states = {(0,)*(3+len(terms)): ()}
    for j in range(n):
        choices = (prefix[j],) if j < len(prefix) else (-1, 1)
        step = (1, x[j], rx[j]) + tuple(v[j] for _, v in terms)
        states = {tuple(a+s*b for a, b in zip(row, step)): y+(s,)
                  for row, y in states.items() for s in choices}
    return max((sum(b*z*z for (b, _), z in zip(terms, row[3:]))
                + 2*(1 if row[1] >= 0 else -1)*row[2] - dot(x, rx)
                + 2*t*(n-abs(row[1])), y)
               for row, y in states.items() if row[0] == 0)


def search(n, edges, terms=(), require_fast=False):
    """Supply a decomposition and bound the residual norm by row sums."""
    a = tuple(tuple(int((min(i, j), max(i, j)) in edges)
                    for j in range(n)) for i in range(n))
    r = [[a[i][j] - sum(b*v[i]*v[j] for b, v in terms)
          for j in range(n)] for i in range(n)]
    t = max(1, max(sum(map(abs, row)) for row in r))
    # Brute force supplies the reference value for every check.
    q = {x: dot(x, matvec(a, x)) for x in balanced(n)}
    s = max(q, key=q.get)
    candidate = fast(a)
    if require_fast:
        assert candidate is not None
    if candidate is not None:
        assert dist(s, candidate) == 0
        assert all(z < q[s] or dist(x, s) == 0 for x, z in q.items())
    queue = []
    updates = 0

    def insert(prefix):
        nonlocal updates
        feasible = [v for v in q if v[:len(prefix)] == prefix]
        if not feasible:
            return
        k = (n-sum(prefix)-len(prefix))//2
        x = prefix+(1,)*k+(-1,)*(n-len(prefix)-k)
        assert x in feasible
        while True:
            key, y = best(prefix, x, terms, r, t)
            direct = []
            for z in feasible:
                sign = 1 if dot(x, z) >= 0 else -1
                diff = tuple(sign*i-j for i, j in zip(z, x))
                upper = q[z]-dot(diff, matvec(r, diff))+4*t*dist(z, x)
                assert q[z] <= upper <= q[z]+8*t*dist(z, x)
                direct.append(upper)
            assert key == max(direct)
            if q[y] <= q[x]:
                heappush(queue, (-key, prefix, x, y))
                return
            x = y
            updates += 1

    insert(())
    near = {z for z in q if q[s]-q[z] <= 16*t*dist(z, s)}
    level = Counter()
    assignments = set()
    while queue:
        neg, prefix, x, y = heappop(queue)
        assert -neg >= q[s]
        if len(prefix) == n:
            assert q[prefix] == q[s]
            assert all(-k <= q[s] for k, *_ in queue)
            return updates
        w = y if dist(s, x) <= dist(s, y) else x
        assert w in near and w[:len(prefix)] == prefix
        assert (len(prefix), w) not in assignments
        assignments.add((len(prefix), w))
        level[len(prefix)] += 1
        assert level[len(prefix)] <= len(near)
        for i in [-1, 1]:
            insert(prefix+(i,))
    raise AssertionError("empty queue")


def check_tilt():
    for u in (Fraction(1, 20), Fraction(2, 3), Fraction(1)):
        for p, q in product([Fraction(i, 8) for i in range(9)], repeat=2):
            if not q < p:
                continue
            a, c = sqrt(p*(1-q)), sqrt(q*(1-p))
            psi = (1-p+p*u)*(1-q+q/u)
            assert abs(psi - (1-(a-c)**2+(a*u-c)**2/u)) < 1e-12
            if c <= a*u:
                assert q <= q/(q+(1-q)*u) <= p*u/(1-p+p*u) <= p
                assert psi <= 1-(1-float(u))*(a-c)**2 + 1e-12
            for k in range(9):
                def mean(prob, v):
                    values = [v]*int(8*prob)+[1]*(8-int(8*prob))
                    vals = [Fraction(1)]
                    for w in values:
                        vals = [x+y*w for x, y in zip(vals+[0], [0]+vals)]
                    return vals[k]/comb(8, k)
                assert mean(p, u)*mean(q, 1/u) <= psi**k
    print("tilted probabilities and fixed-total moment comparisons passed")


if __name__ == "__main__":
    check_tilt()
    pairs = list(combinations(range(4), 2))
    for mask in product((0, 1), repeat=len(pairs)):
        search(4, {e for e, keep in zip(pairs, mask) if keep})
    print("exhaustive order-four search and certificate checks passed")
    rng = Random(71117)
    for n in (6, 8, 10):
        for _ in range(5):
            search(n, {e for e in combinations(range(n), 2) if rng.randrange(2)})
    print("seeded graphs passed")
    n = 12
    terms = [(1, tuple(int(i % 2 == s) for i in range(n))) for s in range(2)]
    edges = {(i, j) for i, j in combinations(range(n), 2) if i % 2 == j % 2}
    assert search(n, edges, terms, True) > 0
    search(n, edges | {(0, 1), (2, 3)}, terms, True)
    print("low-rank examples with and without crossing edges passed")
