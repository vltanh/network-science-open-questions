"""Exact tests for induced walk graphs, using the Python standard library."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd


def multiply(a, b):
    columns = list(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) for col in columns] for row in a]


def characteristic(a):
    """Newton identities. Return constant coefficient first."""
    n = len(a)
    b = a
    traces = []
    co = [1]
    for j in range(1, n+1):
        traces.append(sum(b[i][i] for i in range(n)))
        step = -sum(x*y for x, y in zip(traces, reversed(co)))
        assert step % j == 0
        co.append(step//j)
        b = multiply(a, b)
    return co[::-1]


def outside(poly):
    """Count roots of modulus greater than one by reciprocal-polynomial reduction."""
    while len(poly) > 1:
        root = next((r for r in (1, -1) if sum(a*r**i for i, a in enumerate(poly)) == 0), None)
        if root is None:
            break
        q = [poly[-1]]
        for a in poly[-2:0:-1]:
            q.append(a + root*q[-1])
        assert poly[0] == -root*q[-1]
        poly = q[::-1]
    n = len(poly)-1
    if not n:
        assert poly[0]
        return 0
    a, b = poly[0], poly[-1]
    assert abs(a) != abs(b), poly
    # On the circle the reversed polynomial has the same modulus.
    # A zero on the circle other than ±1 would persist at every reduction.
    q = [b*poly[i]-a*poly[-i-1] for i in range(1, n+1)]
    factor = gcd(*q)
    result = outside([x//factor for x in q])
    return result if abs(a) < abs(b) else n-result


def check_induced():
    assert outside([-4, 0, 1]) == 2
    assert outside([1, 0, 4]) == 0
    assert outside([-1, 0, 1]) == 0
    for d, k in ((2, 3), (3, 2)):
        words = list(product(range(d), repeat=k))
        for mask in range(1 << len(words)):
            kept = [w for i, w in enumerate(words) if mask & (1 << i)]
            a = [[int(u[1:] == v[:-1]) for v in kept] for u in kept]
            b = a
            for _ in range(1, k):
                b = multiply(b, a)
            co = characteristic(b)
            # The normalized full walk loses all memory in k steps.
            # Test the unnormalized kth power at radius d^k / 2.
            scaled = [c*(d**k)**i * 2**(len(co)-1-i) for i, c in enumerate(co)]
            assert outside(scaled) <= 1, (mask, kept)
    print("Exact root counts passed for induced binary triples and ternary pairs.")


def check_trace():
    # Parallel triples 0 to 1 and 2 to 3, completed by a matching.
    edges = [(0, 1)]*3 + [(2, 3)]*3 + [(0, 2), (1, 3)]
    darts = [xy for e in edges for xy in (e, e[::-1])]
    nexts = [[j for j, (w, _) in enumerate(darts) if v == w and j != (i ^ 1)]
             for i, (_, v) in enumerate(darts)]
    forbidden = {frozenset(range(3)), frozenset(range(3, 6))}

    def allowed(word):
        return frozenset(i//2 for i in word) not in forbidden

    blocks = {(a, b, c) for a in range(len(darts)) for b in nexts[a]
              for c in nexts[b] if allowed((a, b, c))}
    neighbors = {s: [s[1:] + (d,) for d in nexts[s[-1]] if s[1:] + (d,) in blocks]
                 for s in blocks}
    paths = Counter((s, s) for s in blocks)
    all_words = [(i,) for i in range(len(darts))]
    distinguished = False
    for k in range(1, 9):
        if k >= 3:
            closed = [w for w in all_words if darts[w[0]][0] == darts[w[-1]][1]]
            direct = sum(all(allowed(w[i:i+3]) for i in range(k-2)) for w in closed)
            transfer = sum(count for (s, t), count in paths.items()
                           if darts[s[0]][0] == darts[t[-1]][1])
            assert direct == transfer
            cyclic = sum(all(allowed((w+w)[i:i+3]) for i in range(k))
                         and w[0] != (w[-1] ^ 1) for w in closed)
            distinguished |= direct != cyclic
            update = Counter()
            for (s, t), count in paths.items():
                for u in neighbors[t]:
                    update[s, u] += count
            paths = update
        if k < 8:
            all_words = [w+(j,) for w in all_words for j in nexts[w[-1]]]
    assert distinguished
    print("Linear closure agrees with the endpoint formula and differs from cyclic closure.")


def check_killing():
    # Reset with probability 2/3, and otherwise stay put. Delete state 1.
    F = Fraction
    for t in (16, 32, 64):
        delta = F(1, t*t)
        rho = 1-F(2, 3)*delta
        assert 1-rho <= 7*delta
        for k in range(96):
            first = (1-delta)*rho**(k-1)*(1-rho) if k else delta
            error = 5*delta*F(3, 4)**k + (20+49*k)*delta**2
            assert abs(1-rho-first) <= error
    # At a vertex of a ten-regular graph with two loops, visiting both
    # implies a local failure. The series includes arbitrary repetitions.
    runs = F(4, 9-3) - F(4, 9-1)
    assert 6**2*runs/(10*9) == F(1, 15)
    print("First-visit bounds and the two-loop rate passed.")


if __name__ == "__main__":
    check_induced()
    check_trace()
    check_killing()
