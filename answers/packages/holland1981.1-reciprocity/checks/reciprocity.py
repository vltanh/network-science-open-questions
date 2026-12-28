"""Finite checks for the dyad likelihood and the projected score."""

from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from itertools import product
from math import factorial


def solve(matrix, rhs):
    """Solve a nonsingular square system over the rationals."""
    n = len(rhs)
    rows = [list(map(Q, row)) + [Q(b)] for row, b in zip(matrix, rhs, strict=True)]
    for i in range(n):
        k = next(j for j in range(i, n) if rows[j][i])
        rows[i], rows[k] = rows[k], rows[i]
        rows[i] = [x / rows[i][i] for x in rows[i]]
        for j in range(n):
            if j != i:
                rows[j] = [x - rows[j][i] * y for x, y in zip(rows[j], rows[i])]
    return [row[-1] for row in rows]


def fit(p, mass):
    """Weighted projection, with the last receiver effect fixed at zero."""
    n = len(p)
    cells = [(i, j) for i in range(n) for j in range(n) if mass[i][j]]
    v = {(i, j): p[i][j] * (1 - p[i][j]) for i, j in cells}
    a = [[Q(0)] * (2*n-1) for _ in range(2*n-1)]
    b = [Q(0)] * (2*n-1)
    for i, j in cells:
        m = mass[i][j] * v[i, j]
        ids = (i, j+n) if j < n-1 else (i,)
        for k in ids:
            b[k] += m * p[j][i]
            for l in ids:
                a[k][l] += m
    coefficients = solve(a, b) + [Q(0)]
    w = {(i, j): p[j][i] - coefficients[i] - coefficients[n+j] for i, j in cells}
    for side in (0, 1):
        for i in range(n):
            assert sum(mass[x][y] * v[x, y] * w[x, y]
                       for x, y in cells if (x, y)[side] == i) == 0
    row = [sum(mass[x][y] * v[x, y] for x, y in cells if x == i) for i in range(n)]
    col = [sum(mass[x][y] * v[x, y] for x, y in cells if y == j) for j in range(n)]
    bias = sum(mass[i][j] * v[i, j] * w[i, j] * (1-2*p[i][j])
               * (1/row[i] + 1/col[j])/2 for i, j in cells)
    info = sum(mass[i][j] * (v[i, j] * w[i, j]**2 + v[i, j]*v[j, i]/2)
               for i, j in cells)
    return w, bias, info


def type_check():
    # Exact projection on type tables, including a finite spacing between copies.
    def types(k, gap):
        def entry(i, j):
            odds = Q(5)**(i % 2 + j % 2) * Q(gap)**(i//2 - j//2) / 15
            return odds / (1+odds)

        p = [[entry(i, j) for j in range(2*k)] for i in range(2*k)]
        return fit(p, [[Q(1, 4*k*k)] * (2*k)] * (2*k))

    # Each margin in fit uses the product of the type proportions.
    # A named sender has twice the corresponding table row weight for k=1.
    w, b, info = types(1, 1)
    assert tuple(w.values()) == (Q(1, 10), -Q(1, 32), -Q(1, 32), Q(1, 40))
    assert (b/2, info) == (-Q(1, 1344), Q(8577, 524288))
    base = (b/2)**2 / info
    assert base == Q(128, 3782457)
    for k in (2, 3, 5):
        errors = []
        for exponent in (7, 9, 12):
            _, b, info = types(k, 10**exponent)
            ratio = (b/(2*k))**2 / info
            errors.append(abs(ratio/(base*k) - 1))
        assert errors[0] > errors[1] > errors[2] and errors[2] < Q(1, 10**7)
    print("Dense type noncentrality", base)


def exact_score():
    n = 3
    a = [Q(1, 7), Q(2), Q(4)]
    b = [Q(2), Q(1, 2), Q(5)]
    p = [[a[i]*b[j]/(1+a[i]*b[j]) for j in range(n)] for i in range(n)]
    mass = [[int(i != j) for j in range(n)] for i in range(n)]
    w, _, info = fit(p, mass)
    arcs = list(w)
    e0 = e1 = e2 = em = 0
    ez = {e: 0 for e in arcs}
    for bits in product((0, 1), repeat=len(arcs)):
        x = dict(zip(arcs, bits))
        z = {(i, j): x[i, j]-p[i][j] for i, j in arcs}
        prob = Q(1)
        for i, j in arcs:
            prob *= p[i][j] if x[i, j] else 1-p[i][j]
        mutual = sum(x[i, j]*x[j, i] for i, j in arcs if i < j)
        score = sum(w[e]*z[e] for e in arcs) + sum(
            z[i, j]*z[j, i] for i, j in arcs if i < j)
        e0 += prob
        e1 += prob * score
        e2 += prob * score**2
        em += prob * mutual * score
        for e in arcs:
            ez[e] += prob * z[e] * score
    assert e0 == 1 and e1 == 0 and em == e2 == info
    for h in (0, 1):
        for k in range(n):
            assert sum(ez[e] for e in arcs if e[h] == k) == 0
    receiver = [[b[j]/(1+b[j]) for j in range(n)] for _ in range(n)]
    assert not any(fit(receiver, mass)[0].values())
    print("Exact score variance", info)


def deviance(m, a):
    return 2*(m * (m/a).ln()-m+a) if m else 2*a


def regular(n, m):
    # With common in- and out-degree three, symmetrizing the fitted logits
    # gives the observed mutual, single and empty proportions.
    total = D(n*(n-1)//2)
    p = D(3)/(n-1)
    q = D(m)/total
    observed = (q, 2*(p-q), 1-2*p+q)
    null = (p*p, 2*p*(1-p), (1-p)**2)
    return 2*total*sum(x*(x/y).ln() for x, y in zip(observed, null) if x)


def sparse():
    with localcontext() as settings:
        settings.prec = 48
        for m in (0, 1, 3, 9, 10):
            n = 256
            edges = {(i, (i+j) % n) for i in range(n) for j in (1, 2, 3)}
            for i in range(5, 16*m, 16):
                # Replace two disjoint arcs to create a mutual pair at i.
                edges.difference_update({(i+1, i+4), (i-3, i)})
                edges.update({(i+1, i), (i-3, i+4)})
            assert len(edges) == n*3
            assert sum((j, i) in edges for i, j in edges) == 2*m
            for side in (0, 1):
                assert all(sum(e[side] == i for e in edges) == 3 for i in range(n))
            target = deviance(D(m), D("4.5"))
            err = [abs(regular(n, m)-target) for n in (256, 10**4, 10**7, 10**10)]
            assert all(x > y for x, y in zip(err, err[1:])) and err[-1] < D("1e-7")

        a = D("4.5")
        keep = [m for m in range(20) if deviance(D(m), a) <= D("3.84")]
        assert keep == list(range(2, 10))
        size = 1 - (-a).exp() * sum(a**m / factorial(m) for m in keep)
        assert D("0.07819221") < size < D("0.07819222")
        print("Pilot limit at 3.84", size)


if __name__ == "__main__":
    type_check()
    exact_score()
    sparse()
