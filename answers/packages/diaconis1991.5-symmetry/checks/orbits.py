"""Exact checks for the conductance bounds and the prescribed orbit construction."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod


def conductance(n, edge):
    """Minimize the smaller-volume cut ratio, taking one side per partition."""
    degrees = [0] * n
    edges = []
    for i, j in combinations(range(n), 2):
        if edge(i, j):
            degrees[i] += 1
            degrees[j] += 1
            edges.append((1 << i, 1 << j))
    total = sum(degrees)
    best = F(1)
    for mask in range(1, 1 << (n - 1)):
        volume = sum(d for i, d in enumerate(degrees) if mask & (1 << i))
        cut = sum(bool(mask & i) != bool(mask & j) for i, j in edges)
        best = min(best, F(cut, min(volume, total - volume)))
    return best


def cuts():
    for q in range(3, 8):
        assert conductance(2*q, lambda i, j: i//q == j//q or i%q == j%q) == F(1, q)
    for q in (2, 3, 4):
        h = conductance(q*q, lambda i, j: i//q == j//q or i%q == j%q)
        assert h == F((q+1)//2, 2*(q-1))
    # Unequal bipartition sizes test the volume denominator.
    assert conductance(7, lambda i, j: i < 2 <= j) == F(5, 9)
    for n in range(8, 13):
        tree = {(0, 1), (0, 2), (2, 3), (0, 4)} | {(i, i+1) for i in range(4, n-1)}
        assert conductance(n, lambda i, j: (i, j) not in tree) >= F(1, 4)


def add(x, y, mod):
    return tuple((a+b) % m for a, b, m in zip(x, y, mod, strict=True))


def hamming():
    for d in range(1, 5):
        box = (3,) * d
        unit = [x for x in product(range(3), repeat=d) if sum(map(bool, x)) == 1]
        reach = {(0,) * d}
        for n in range(1, d+4):
            reach = {add(x, y, box) for x in reach for y in unit}
            if n >= 2:
                assert reach == {x for x in product(range(3), repeat=d)
                                 if sum(map(bool, x)) <= n}


def diameter_two():
    """Build the generators for D=2 and profile (1/2,1/2)."""
    q, r, N = 3, 21, 5
    mod = q, q, r, r, N
    H, V = set(), set()
    for g in product(*map(range, mod)):
        a, b, c, d, y = g
        if bool(a) != bool(b) and bool(c) != bool(d):
            H.add(g)
        if not (a or b) and c and d and y in (1, N-1):
            V.add(g)
    assert len(H) == len(V) == 800
    assert (1, 1, 0, 0, 0) not in H | V
    sums = Counter(add(x, y, mod) for x in H for y in H)
    assert len(sums) == prod(mod)
    # By translation invariance two-step counts are common neighbor counts.
    assert min(sums[g] for g in H) >= (q-2)*(r-2)*N
    assert {sums[g] for g in V} == {4*(q-1)*N}
    neighbors = H | V
    assert all(sum(add(g, z, mod) in neighbors for z in neighbors) == sums[g] for g in V)
    assert sum(g[0] != 0 for g in neighbors) == len(H)//2

def walks(factors, length):
    """Closed and adjacent-pair counts from the root of a Cartesian product."""
    mod = tuple(l*b for l, b in factors)
    steps = []
    for i, (l, b) in enumerate(factors):
        for direction in (-1, 1):
            for j in range(b):
                # Use (cycle position, copy) at each coordinate.
                steps.append((i, direction, j))
    root = (0,) * len(mod)
    targets = [root]
    for i, (_, b) in enumerate(factors):
        targets.append(root[:i] + (b,) + root[i+1:])
    state = Counter({root: 1})
    rows = []
    for n in range(length+1):
        rows.append([state[t] for t in targets])
        if n == length:
            break
        after = Counter()
        for x, count in state.items():
            for i, direction, j in steps:
                b = factors[i][1]
                y = ((x[i]//b + direction)*b + j) % mod[i]
                after[x[:i] + (y,) + x[i+1:]] += count
        state = after
    return list(zip(*rows, strict=True))


def weave(x, y):
    return tuple(sum(comb(n, j)*x[j]*y[n-j] for j in range(n+1)) for n in range(len(x)))


def separate():
    for factors in (((5, 1), (7, 1)), ((5, 2), (7, 2), (9, 2))):
        m = max(l for l, _ in factors)-1
        direct = walks(factors, m)
        parts = [walks((factor,), m) for factor in factors]
        for i, (l, _) in enumerate(factors):
            diagonal, edge = parts[i]
            assert not any(diagonal[1:l:2]) and not any(edge[:l-1:2]) and edge[l-1]
            for j, (closed, _) in enumerate(parts):
                if i != j:
                    edge = weave(edge, closed)
            assert edge == direct[i+1]
        assert len(set(direct[1:])) == len(factors)


def parameters():
    for d, b in product(range(2, 6), [(1, 1), (1, 1, 1), (2, 2, 5, 3)]):
        N = prod((5+2*i)*v for i, v in enumerate(b[1:]))
        A = d*d*N
        a = F(b[0], sum(b))
        for t in (1, 7, 31):
            r = 1 + A*t
            q = 1 + 2*b[0]*A**(d-2)*t**(d-1)
            assert A*(q-1)*(r-1) == 2*b[0]*(r-1)**d
            assert (q-2)*(r-2) > 2*d*(q-1)
            assert a*(q+1)/(2*(q-1)) - a/2 == a/(q-1)
        for q in (4, 6, 20):
            r = 1 + A*(q-1)
            c = 2*b[0]*(r-1)**(d-2)
            degrees = [A*c*(q-1)*(r-1)] + [2*v*(r-1)**d for v in b[1:]]
            assert [F(v, sum(degrees)) for v in degrees] == [F(v, sum(b)) for v in b]
            assert (q-2)*(r-2) > 2*d*(q-1)
            gap = a*q/(d*(q-1))
            assert F(q*d*(r-1)*c*N, sum(degrees)) == gap
            # On y orthogonal to constants the Y eigenvalue lies in [-1,1].
            upper = []
            for i, j in product(range(d+1), repeat=2):
                x = 1 - F(i*q, d*(q-1))
                z = 1 - F(j*r, d*(r-1))
                both = F(-1, r-1)**j
                if i+j:
                    upper.append(a*x*z + (1-a)*both)
                upper.append((1-a)*abs(both))
            assert max(upper) == 1-gap


if __name__ == "__main__":
    cuts()
    hamming()
    diameter_two()
    separate()
    parameters()
    print("Exact cuts, diameter, walk counts, orbit proportions and spectral bounds passed.")
