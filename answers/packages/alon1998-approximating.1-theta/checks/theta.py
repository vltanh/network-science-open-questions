"""Deterministic finite checks for the cube, sampling and matrix estimates."""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod


def cube():
    w = 4
    r = w * w
    t = (r + w) // 2
    flips = [sum(1 << i for i in I) for I in combinations(range(r), t)]
    eig = []
    for j in range(r + 1):
        mask = (1 << j) - 1
        direct = sum((-1) ** (x & mask).bit_count() for x in flips)
        coeff = sum((-1) ** (i + j) * comb((r - w) // 2, i) * comb(w, j - 2 * i)
                    for i in range(j // 2 + 1))
        assert direct * comb(r, j) == len(flips) * coeff
        eig.append(F(direct, len(flips)))
    assert eig == eig[::-1]
    assert sum(comb(r, j) * x * x for j, x in enumerate(eig)) == F(2**r, len(flips))
    even = [x for x in range(1 << r) if x.bit_count() % 2 == 0]
    assert all((r - 2*x.bit_count() + w == 0) == (x.bit_count() == t) for x in even)
    for a, b in [(4, 6), (0, 0), (8, 10)]:
        A = [x for x in even if x.bit_count() == a]
        B = [x for x in even if x.bit_count() == b]
        edge = sum((A[0] ^ y).bit_count() == t for y in B)
        count = comb(a, (a + b - t) // 2) * comb(r - a, (b - a + t) // 2) if a+b >= t else 0
        assert edge == count
    base = [0, 3, flips[0], flips[-1]]

    def u(x):
        return [(-1) ** ((x >> i) & 1) for i in range(r)] + [2]

    def tensor(x):
        return [a*b for a, b in product(u(x[0]), u(x[1]))]

    def dot(a, b):
        return sum(x*y for x, y in zip(a, b))

    for x, y in product(product(base, repeat=2), repeat=2):
        d = dot(tensor(x), tensor(y))
        assert tensor(x)[-1] ** 2 * (w+1) ** 2 == (r+w) ** 2
        assert d == prod(dot(u(a), u(b)) for a, b in zip(x, y))
        assert (d == 0) == any((a ^ b).bit_count() == t for a, b in zip(x, y))


def sampling():
    V = range(4)
    pairs = list(combinations(V, 2))
    for mask in range(2**len(pairs)):
        E = {pair for i, pair in enumerate(pairs) if (mask >> i) & 1}

        def edge(x, y):
            return (min(x, y), max(x, y)) in E

        def avoids(L):
            return not any(edge(x, y) for x, y in combinations(L, 2))

        subsets = [S for k in range(5) for S in combinations(V, k)]
        for b in range(1, 4):
            dens = min(max(sum(edge(x, y) for y in S) for x in S)/F(len(S))
                       for S in subsets if len(S) > b)
            if not dens:
                continue
            q = 1 - dens / 2
            c = (len(V) + b - 1) // b
            for S in subsets:
                L = [x for x in S if sum(not edge(x, y) for y in S) > q * len(S)]
                assert len(L) <= max(b, q * len(S))
                t = 0
                while q**t * len(S) > b:
                    t += 1
                for k in range(5):
                    count = sum(avoids(word) for word in product(S, repeat=k))
                    assert count <= b**k * (1 + k*c)**t
        for k in range(4):
            W = sum(avoids(L) for L in product(V, repeat=k))
            T = sum(all(avoids(col) for col in zip(*L))
                    for L in product(product(V, repeat=2), repeat=k))
            assert T == W**2
        # Encode the bipartite avoidance event for every pair of lists.
        for X in product(V, repeat=3):
            S = list(V)
            chosen = []
            while len(S) > 1:
                i = next((i for i in range(3) if i not in chosen
                          and 2 * sum(edge(X[i], y) for y in S) >= len(S)), None)
                if i is None:
                    break
                chosen.append(i)
                S = [y for y in S if not edge(X[i], y)]
            assert S == [y for y in V if all(not edge(X[i], y) for i in chosen)]
            if len(S) > 1:
                assert all(2 * sum(edge(X[i], y) for y in S) < len(S)
                           for i in range(3) if i not in chosen)
            for Y in product(V, repeat=3):
                if not any(edge(x, y) for x in X for y in Y):
                    assert set(Y) <= set(S)


def moments():
    V = range(5)
    for weights in product([0, 1, 2], repeat=5):
        def M(i, j):
            return 1 if i == j else F((-1)**(i+j), 3) if (i-j) % 5 in (1, 4) else 0
        a = weights
        trace = sum(a[i]*a[j]*a[k]*M(i,j)*M(j,k)*M(k,i) for i,j,k in product(V, repeat=3))
        repeat = sum(a[i]**2*a[j]*M(i,j)**2 for i,j in product(V, repeat=2))
        assert trace == 3 * repeat - 2 * sum(x**3 for x in a)
        for p in range(7):
            D = sum(a[i]**(p+1)*a[j]**(p+1)*abs(M(i,j)) for i,j in product(V, repeat=2))
            assert D <= sum(a[i]**(p+2)*a[j]**p*abs(M(i,j)) for i,j in product(V, repeat=2))
    for x in map(lambda i: F(i, 96), range(49)):
        assert 1 - 432*x**3*(x/4-x**3) == (12*x*x+1)*(6*x*x-1)**2


def hexagon():
    for q in range(2, 33):
        degree = q*(q+1)
        spec = [degree, 2*q-1, -1, -q-1]
        vals = [x*x-(q-1)*x-degree for x in spec]
        assert vals == [q**3*(q+1), q*(q-2), -q*q, q*(q+1)]
        assert F(min(vals), vals[0]) == -F(1, q*(q+1))
        assert q**5 == (q+1)*(1+q*q+q**4) - 1 - degree - vals[0]


if __name__ == "__main__":
    for check in [cube, sampling, moments, hexagon]:
        check()
        print(check.__name__, "passed")
