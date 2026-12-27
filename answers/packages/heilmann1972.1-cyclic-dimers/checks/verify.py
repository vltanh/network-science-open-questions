"""Exact finite tests for the periodic and finite matching estimates."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from random import Random

from periods import Pattern, add


def polynomial(n, weights):
    """Matching sums by size on induced subgraphs, computed by deleting a site."""
    neighbors = [[] for _ in range(n)]
    for (u, v), w in weights.items():
        assert 0 <= u < v < n
        neighbors[u].append((1 << v, w))

    @cache
    def visit(mask):
        if mask == 0:
            return (1,)
        first = mask & -mask
        rest = mask ^ first
        z = list(visit(rest)) + [0]
        for bit, w in neighbors[first.bit_length() - 1]:
            if bit & rest:
                for j, val in enumerate(visit(rest ^ bit)):
                    z[j + 1] += w * val
        if not z[-1]:
            z.pop()
        return tuple(z)

    return visit


def exact_law(n, weights):
    counts = polynomial(n, weights)
    full = (1 << n) - 1
    coefficients = counts(full)
    z = sum(coefficients)
    assert all(y*y >= x*t for x, y, t in zip(coefficients, coefficients[1:], coefficients[2:]))
    p = [sum(counts(full ^ (1 << i))) for i in range(n)]
    joint = {(i, j): sum(counts(full & ~(1 << i) & ~(1 << j)))
             for i, j in product(range(n), repeat=2)}
    for u, v, w in product(range(n), repeat=3):
        if u != w:
            assert joint[u, w]*p[v] <= joint[u, v]*p[w] + joint[v, w]*z
    for i in range(n):
        assert p[i] + sum(b*joint[e] for e, b in weights.items() if i in e) == z


def base_tests():
    for n in range(1, 6):
        edges = list(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            weights = {e: 1 + (i*17 + mask) % 9 for i, e in enumerate(edges) if mask >> i & 1}
            exact_law(n, weights)
    for n in range(3, 32):
        cycle = {tuple(sorted((i, (i+1) % n))): 1 for i in range(n)}
        counts = polynomial(n, cycle)((1 << n)-1)
        assert counts[-1] == (n if n % 2 else 2)
        assert len(counts) == n//2 + 1


def decorated(q, switch):
    n = 4*q
    edges = {(i, (i+1) % n) for i in range(1, n, 2)}
    for i in range(0, n, 2):
        a = n + 2*i
        edges.update((a+j, a+(j+1) % 4) for j in range(4))
        edges.update(((i, a), (a+1, i+1)))
    if switch:
        edges.remove((n+1, 1))
        edges.remove((2*q-1, 2*q))
        edges.update(((n+1, 2*q-1), (1, 2*q)))
    return {tuple(sorted(e)): 1 for e in edges}


def defect_tests():
    for q in range(2, 7):
        before, after = (decorated(q, b) for b in (False, True))
        assert Counter(v for e in before for v in e) == Counter(v for e in after for v in e)
        n = 12*q
        for edges, target in ((before, 2**(2*q) + 1), (after, 2**(q+1) + 2**(q-1))):
            # Eliminate in cyclic order, treating a square together with its first pole.
            order = [i for j in range(0, 4*q, 2)
                     for i in (j, *range(4*q+2*j, 4*q+2*j+4), j+1)]
            perm = {v: i for i, v in enumerate(order)}
            w = {tuple(sorted(map(perm.get, e))): 1 for e in edges}
            p = polynomial(n, w)((1 << n) - 1)
            assert len(p) == n//2 + 1 and p[-1] == target


def exact_quotient(g, basis):
    """Enumerate cells independently by residues of adjugate coordinates."""
    if g.d == 1:
        det = basis[0][0]

        def key(x):
            return (x[0] % det,)
    else:
        (a, b), (c, d) = basis
        det = abs(a*d - b*c)

        def key(x):
            i, j = x
            return ((d*i-c*j) % det, (a*j-b*i) % det)

    reps = {key(x): x for x in product(range(det), repeat=g.d)}
    assert len(reps) == det
    cells = {k: i*g.order for i, k in enumerate(reps)}
    edges = {}
    for k, x in reps.items():
        for i, j, u in g.edges:
            s, t = cells[k]+i, cells[key(add(x, u))]+j
            if s != t:
                edges[min(s, t), max(s, t)] = 1
    n = det*g.order
    return len(polynomial(n, edges)((1 << n)-1)) - 1


def inspect(g, rule):
    # Incoming and outgoing conditions at a cell can be tested without a large torus.
    assert {e[0] for c in rule.cycles for e in c}.isdisjoint(rule.holes)
    for cycle in rule.cycles:
        assert len(cycle) % 2
        assert all(e[1] == f[0] for e, f in zip(cycle, cycle[1:] + cycle[:1]))
    p = rule.period()
    assert p > 0 and p & (p-1) == 0
    all_edges = set(rule.pairs).union(*map(set, rule.cycles))
    for i, j, v in all_edges:
        assert (i, j, v) in g.edges or (j, i, tuple(-t for t in v)) in g.edges
    for t in (-7, 0, 1, p//2, 2*p-1):
        x = tuple(t + 17*i for i in range(g.d))
        hits = Counter(rule.holes)
        hits.update(e[0] for e in rule.outgoing(x))
        for e in all_edges:
            y = tuple(v-w for v, w in zip(x, e[2]))
            if e in rule.outgoing(y):
                hits[e[1]] += 1
        assert hits == Counter(range(g.order))
        for i in range(g.d):
            step = rule.moduli[i] or p
            y = tuple(v + (step if i == j else 0) for j, v in enumerate(x))
            assert list(rule.outgoing(x)) == list(rule.outgoing(y))


def periods_tests():
    rng = Random(19720807)
    for q in range(1, 4):
        shifts = [(i, j, (1,)) for i in range(q) for j in range(q)]
        shifts += [(i, j, (0,)) for i, j in combinations(range(q), 2)]
        for mask in range(1 << len(shifts)):
            g = Pattern(q, 1, (e for j, e in enumerate(shifts) if mask >> j & 1))
            density, divisor = g.threshold()
            rule = g.optimum()
            assert rule.density == density and rule.period() % divisor == 0
            inspect(g, rule)
            for n in (3, 4, 5, 6):
                mat = [(n,)]
                assert g.torus(mat) == exact_quotient(g, mat)
                if n == 4:
                    assert Fraction(g.torus(mat), n*q) == g.optimum(n).density

    for _ in range(360):
        q = rng.randrange(1, 10)
        edges = []
        for _ in range(rng.randrange(4*q)):
            i, j = rng.choices(range(q), k=2)
            u = tuple(rng.randint(-4, 4) for _ in range(2))
            if i != j or any(u):
                edges.append((i, j, u))
        g = Pattern(q, 2, edges)
        rule = g.optimum()
        inspect(g, rule)
        density, divisor = g.threshold()
        assert density == rule.density and rule.period() % divisor == 0
        mat = [(2, 1), (1, 2)]
        if q <= 6:
            assert g.torus(mat) == exact_quotient(g, mat)
        n = 2 ** rng.randrange(1, 6)
        finite = g.optimum(n)
        inspect(g, finite)
        assert n % finite.period() == 0
        assert g.torus([(n, 0), (0, n)]) == n*n*q*finite.density
        k = 2 ** rng.randrange(0, 6)
        torus = g.optimum((n, k))
        inspect(g, torus)
        assert g.torus([(n, 0), (0, k)]) == n*k*q*torus.density
        n = (1 << rng.randrange(0, 9)) * 1000003
        top = g.torus([(n, 0), (0, n)])
        assert (top == density*n*n*q) == (n % divisor == 0)

    for k in (0, 1, 5, 60, 240):
        g = Pattern(1, 1, [(0, 0, (2**k,))])
        assert g.threshold() == (Fraction(1, 2), 2**(k+1))
        inspect(g, g.optimum())


if __name__ == "__main__":
    base_tests()
    defect_tests()
    periods_tests()
    print("Vacancy, coefficient, switch, winding and matching checks passed.")
