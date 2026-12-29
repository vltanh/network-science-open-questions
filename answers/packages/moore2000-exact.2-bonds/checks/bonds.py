"""Exact site-rooted probabilities on a finite-range line or a simple ring."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import factorial


@cache
def partitions(n):
    """Restricted growth strings, one per set partition."""
    if not n:
        return ((),)
    return tuple(p + (j,) for p in partitions(n-1)
                 for j in range(max(p, default=-1)+2))


def connected(n, edges, q):
    """All-terminal reliability by partition inversion, n positive."""
    return sum((-1)**max(a) * factorial(max(a)) *
               q**sum(a[i] != a[j] for i, j in edges)
               for a in partitions(n))


def support(k, points, q, length=None):
    n = len(points)
    edges = []
    for i, j in combinations(range(n), 2):
        d = points[j] - points[i]
        if d <= k or (length is not None and length-d <= k):
            edges.append((i, j))
    degree = 2*k if length is None else min(2*k, length-1)
    return q**(degree*n-2*len(edges)) * connected(n, edges, q)


def gaps(k, n, p):
    """Probability on the infinite line from the finite sum over gaps."""
    if not n:
        return Q(0)
    q = 1-Q(p)
    total = Q(0)
    for steps in product(range(1, k+1), repeat=n-1):
        points = [0]
        for d in steps:
            points.append(points[-1]+d)
        total += support(k, points, q)
    return n*total


def ring(k, n, p, length):
    """Simple ring of any positive circumference."""
    if not 1 <= n <= length:
        return Q(0)
    return sum(support(k, (0,)+xs, 1-Q(p), length)
               for xs in combinations(range(1, length), n-1))


def next_states(k, state):
    """Blocks are tuples of ages, including age zero."""
    for d in range(1, k+1):
        near = [i for block in state for i in block if i+d <= k]
        m = len(near)
        for bits in product((0, 1), repeat=m):
            neighbors = {x for x, bit in zip(near, bits) if bit}
            new = [0]
            groups = []
            for block in state:
                live = tuple(x+d for x in block if x+d < k)
                if neighbors.intersection(block):
                    new.extend(live)
                elif live:
                    groups.append(live)
                else:
                    break
            else:
                groups.append(tuple(sorted(new)))
                yield tuple(sorted(groups)), len(neighbors), 2*k-m-len(neighbors)


def matrix(k, p):
    """Sparse row representation on all states reachable by admissible choices."""
    start = ((0,),)
    rows = {}
    todo = [start]
    p = Q(p)
    while todo:
        state = todo.pop()
        if state in rows:
            continue
        row = Counter()
        for target, opened, closed in next_states(k, state):
            row[target] += p**opened * (1-p)**closed
            if target not in rows:
                todo.append(target)
        rows[state] = row
    return rows


def line(k, upto, p):
    """Site probabilities indexed from zero through upto."""
    rows = matrix(k, p)
    v = {((0,),): (1-Q(p))**(2*k)}
    result = [Q(0)]
    for n in range(1, upto+1):
        result.append(n*sum(a for state, a in v.items() if len(state) == 1))
        w = Counter()
        for s, a in v.items():
            for t, b in rows[s].items():
                w[t] += a*b
        v = w
    return result


def enumerate_ring(k, p, length):
    """Independent check by exposing every edge and exploring from site zero."""
    edges = [(i, j) for i, j in combinations(range(length), 2)
             if min(j-i, length+i-j) <= k]
    ans = Counter()
    for bits in product((0, 1), repeat=len(edges)):
        adj = [[] for _ in range(length)]
        for (i, j), bit in zip(edges, bits):
            if bit:
                adj[i].append(j)
                adj[j].append(i)
        reached = {0}
        todo = [0]
        while todo:
            for x in adj[todo.pop()]:
                if x not in reached:
                    reached.add(x)
                    todo.append(x)
        m = sum(bits)
        ans[len(reached)] += p**m * (1-p)**(len(edges)-m)
    return ans


def check_printed(p):
    # Denominator coefficients from Moore and Newman, Phys. Rev. E 62, (31).
    q = 1-p
    d = [1, -4*p+4*p*p-p**3, 2*p**5-p**6+p**4+3*p*p-5*p**3,
         -3*p**5+p**6+3*p**4-p**3]
    numerator = [0, q**4, q**4*(-2*p+p**3), q**4*(p*p-p**3)]
    h = line(2, 16, p)
    density = [Q(0)] + [h[n]/n for n in range(1, len(h))]
    for n in range(len(h)):
        assert sum(x*density[n-i] for i, x in enumerate(d) if i <= n) == (
            numerator[n] if n < len(numerator) else 0)
    assert h[2] == 4*p*q**6


def check():
    for k in range(1, 6):
        assert len(matrix(k, Q(1, 2))) == len(partitions(k+1))-len(partitions(k))
    for p in (Q(0), Q(1, 3), Q(3, 4), Q(1)):
        check_printed(p)
        q = 1-p
        for k in range(1, 5):
            h = line(k, 6, p)
            assert h[1] == q**(2*k)
            assert h[2] == 2*k*p*q**(4*k-2)
            for n in range(1, 6):
                assert gaps(k, n, p) == h[n]
                if k == 1:
                    assert h[n] == n*p**(n-1)*q**2
        if p == Q(1, 3):
            for k, n in ((1, 3), (1, 5), (2, 3), (2, 4), (3, 3), (3, 4)):
                base = gaps(k, n, p)
                assert ring(k, n, p, k*n+1) == base
                assert ring(k, n, p, k*n) == base+(1+n*q)*p**n*q**(2*n*(k-1))
    p = Q(2, 5)
    for length, k in ((1, 2), (2, 1), (3, 3), (5, 1), (5, 2), (6, 2), (7, 2), (6, 3)):
        actual = enumerate_ring(k, p, length)
        assert sum(actual.values()) == 1
        for n in range(length+2):
            assert actual[n] == ring(k, n, p, length)
    print("Gap sums, transfer, printed density, ring enumeration and wrap checks passed.")


if __name__ == "__main__":
    check()
