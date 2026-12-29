"""Finite pointwise and singular-step tests using only the standard library."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import ceil, comb, exp, factorial, log, perm, prod


def cycle(n):
    return {tuple(sorted((i, (i+1) % n))) for i in range(n)}


def blocks(size, count):
    return {e for j in range(count)
            for e in combinations(range(j*size, (j+1)*size), 2)}


def verify(n, edges):
    """Sum paths exactly by remaining sets. Independently count admissible pairs."""
    edges = sorted(edges)
    m = len(edges)
    d = 2*m//n
    threshold = ceil(n/log(n))
    all_pairs = set(combinations(range(n), 2))
    sites = range(m)
    assert all(sum(u in e for e in edges) == d for u in range(n))
    assert set(edges) <= all_pairs and len(set(edges)) == m >= 3
    pair_terms = [(i, j) for i, j in combinations(sites, 2)
                  if set(edges[i]) & set(edges[j])]
    triples = [(i, g, j) for g, (u, v) in enumerate(edges)
               for i in sites if i != g and u in edges[i]
               for j in sites if j != g and v in edges[j]]
    assert len(pair_terms) == m*(d-1) and len(triples) == m*(d-1)**2
    pair_terms.extend((i, j) for (i, g, j) in triples)
    neighbors = [set() for _ in sites]
    for i, j in pair_terms:
        neighbors[i].add(j)
        neighbors[j].add(i)
    path, direct = [F(1)], [F(1)]
    deltas = [0]*(m+1)
    increments = [0.0]
    singular = False
    for mask in range(1, 1 << m):
        subset = {i for i in sites if mask & 1 << i}
        t = len(subset)
        r = [sum(u in edges[i] for i in subset) for u in range(n)]
        allowed = all_pairs - {edges[i] for i in sites if i not in subset}
        available = sum(r[u]*r[v] for u, v in allowed)
        B = comb(2*t, 2)
        A = sum(i in subset and j in subset for i, j in pair_terms)
        C = sum({i, g, j} <= subset for i, g, j in triples)
        bad = A-C
        assert 0 <= bad <= A <= 4*comb(t, 2) and B-bad == available > 0
        deltas[t] += bad
        if 4*bad > 3*B:
            singular = True
            center = max(subset, key=lambda i: len(neighbors[i] & subset))
            star = {center} | (neighbors[center] & subset)
            assert B*(len(star)-1) >= bad*(t-1)
            cover = set(edges[center])
            for u in edges[center]:
                cover.update(v for e in edges if u in e for v in e)
            assert all(cover.intersection(edges[i]) for i in star)
            weights = [r[edges[i][0]]*r[edges[i][1]] for i in star]
            assert sum(F(1, w) for w in weights) <= len(cover) <= 2*(d+1)
            assert len(star)**2 <= len(cover)*available
        path.append(sum(path[mask ^ (1 << i)] for i in subset)*F(B, t*available))
        direct.append(sum(r[edges[i][0]]*r[edges[i][1]]*direct[mask ^ (1 << i)]
                          for i in subset)/available)
        u = (A - (C if t >= threshold else 0))/B
        increments.append(u + u*u/2 + 2*u**3)
    if n == 6 and d == 5:
        assert singular
    L = F(0)
    for t in range(1, m+1):
        z = m*((d-1)*d*F(perm(t, 2), perm(m, 2))
               - (d-1)**2*F(perm(t, 3), perm(m, 3)))/comb(2*t, 2)
        assert z*comb(m, t)*comb(2*t, 2) == deltas[t]
        L += z + z*z/2
    assert log(path[-1]) >= float(L)-1e-12
    mass = (path[-1]*factorial(m)*factorial(d)**n
            /prod(comb(2*t, 2) for t in range(1, m+1)))
    assert direct[-1] == mass
    if m <= 6:
        verify_tilt(m, increments)
    print(f"n={n}, d={d}, one-run mass={mass}, singular={singular}")
    return mass


def verify_tilt(m, steps):
    """Check the assignment injection and moment bound on small orders."""
    ranks = range(m)
    orders = list(permutations(ranks))

    def score(pi):
        mask, value = 0, 0.0
        for i in pi:
            mask |= 1 << i
            value += steps[mask]
        return value

    tilted = [(pi, exp(score(pi))) for pi in orders]
    total = sum(w for pi, w in tilted)
    bound = 1.0
    for count in range(1, m+1):
        for positions in combinations(ranks, count):
            part = defaultdict(float)
            for pi, w in tilted:
                part[tuple(pi[j] for j in positions)] += w
            bound = max(bound, (perm(m, count)*max(part.values())/total)**(1/count))
            if count <= m//2:
                targets = set(range(m//2, m)) - set(positions)
                images = set()
                for pi in orders:
                    if tuple(pi[j] for j in positions) != tuple(range(count)):
                        continue
                    for dest in permutations(targets, count):
                        rho = list(pi)
                        for j, k in zip(positions, dest):
                            rho[j], rho[k] = rho[k], rho[j]
                        assert tuple(rho) not in images
                        images.add(tuple(rho))

    def y(j, i):
        return exp((i % 3)/(1+j))-1

    lhs = sum(w * prod(1 + y(j, pi[j]) for j in ranks) for pi, w in tilted)/total
    rhs = prod(1 + exp(1)*bound*sum(y(j, i) for i in ranks)/m for j in ranks)
    assert lhs <= rhs + 1e-10


if __name__ == "__main__":
    assert __debug__
    assert verify(6, blocks(2, 3)) == F(1, 15)
    all6 = set(combinations(range(6), 2))
    for complement in (False, True):
        graphs = [cycle(6), blocks(3, 2)]
        a, b = [verify(6, all6-g if complement else g) for g in graphs]
        success = 60*a + 10*b
        assert 0 < success <= 1
        assert min(70*a, 70*b) <= success <= max(70*a, 70*b)
        print(f"success={success}, pointwise ratios={70*a/success}, {70*b/success}")
    verify(8, blocks(4, 2))
    verify(6, all6)
    for x, y, z, w in product(range(-2, 3), repeat=4):
        if x >= max(y, z, w):
            assert abs(exp(x)-exp(y)-exp(z)+exp(w)) <= (
                exp(x)*((x-y)*(x-z)+abs(x-y-z+w))+1e-12)
    print("Finite tests passed.")
