"""Exact checks of path weights, centred residuals and the tilt constants."""

from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb, factorial, prod


def powerset(m, k):
    return [frozenset(s) for s in combinations(range(m), k)]


def check_graph(n, edges):
    """Compare growth by admissible pairs to a uniform order of the target."""
    edges = tuple(sorted({tuple(sorted(e)) for e in edges}))
    m = len(edges)
    at = [{i for i, e in enumerate(edges) if v in e} for v in range(n)]
    d = len(at[0])
    assert all(len(s) == d for s in at)
    line = [(i, j) for s in at for i, j in combinations(s, 2)]
    paths = [(i, g, j) for g, (u, v) in enumerate(edges)
             for i in at[u] - {g} for j in at[v] - {g}]
    assert len(line) == m*(d-1)
    assert len(paths) == m*(d-1)**2
    assert sum(bool(set(edges[i]) & set(edges[j])) for i, _, j in paths) <= m*(d-1)
    direct = {frozenset(): F(1)}
    weighted = {frozenset(): F(1)}
    for t in range(1, m+1):
        b = comb(2*t, 2)
        p = F(t, m)
        samples = powerset(m, t)
        deltas = []
        offsets = set()
        for s in samples:
            rem = [len(ind & s) for ind in at]
            present = {e for i, e in enumerate(edges) if i not in s}
            good = sum(rem[u]*rem[v] for u, v in combinations(range(n), 2)
                       if (u, v) not in present)
            bad = sum(comb(r, 2) for r in rem) + sum(rem[u]*rem[v] for u, v in present)
            assert good > 0 and good + bad == b
            y = [int(i in s)-p for i in range(m)]
            pair = sum(y[i]*y[j] for i, j in line)
            opposite = sum(y[i]*y[j] for i, _, j in paths)
            cubic = sum(y[i]*y[g]*y[j] for i, g, j in paths)
            offsets.add(bad - ((1-2*(d-1)*p)*pair + (1-p)*opposite - cubic))
            deltas.append(bad)
            direct[s] = sum(direct[s-{i}]*rem[edges[i][0]]*rem[edges[i][1]]
                            for i in s)/good
            weighted[s] = sum(weighted[s-{i}] for i in s)*F(b, t*(b-bad))
        expected = (F((d-1)*t*(t-1), m-1)
                    + F((d-1)**2*t*(t-1)*(m-t), (m-1)*(m-2)))
        assert sum(deltas) == len(samples)*expected
        assert len(offsets) == 1

    initial = frozenset(range(m))
    pairing = F(factorial(d)**n, prod(range(1, 2*m, 2)))
    assert direct[initial] == pairing*weighted[initial]
    return direct[initial]


def check_kernel():
    # On 0 < u < v < 1 represent terms as (coefficient, u power, v power, log v power).
    terms = [(F(1), 1, 0, 0), (F(1), 0, 1, 0), (F(-1), 0, 0, 1), (F(-3, 2), 0, 0, 0)]

    def integrate(c, i, j, k):
        return c*F((-1)**k*factorial(k), (i+1)*(i+j+2)**(k+1))

    square = [(a*b, i+x, j+y, k+z)
              for a, i, j, k in terms for b, x, y, z in terms]
    assert 2*sum(integrate(*term) for term in square) == F(1, 12)
    assert 2*sum(integrate(-c, i, j, k+1) for c, i, j, k in terms) == F(1, 12)
    # For one uniform mark the threshold indicators have covariance min(p,r)-p*r.
    assert 2*(F(1, 4)-F(1, 3)+F(1, 8)) == F(1, 12)


def check_swaps():
    """Average rank tests over every permutation of a fixed set of marks."""
    for t in range(1, 5):
        for cubic in (False, True):
            base = direct = cross = 0
            for u in permutations(range(5)):
                x = [int(y < t) for y in u]
                f = (x[0]-x[1])*(x[2]-x[3])
                if cubic:
                    f *= 5*x[4]-t

                def k(i, j):
                    return (u[i]+u[j])**3

                base += f
                direct += f*(k(0, 2)+k(1, 4)+k(4, 3)+k(0, 1))
                cross += f*(k(0, 2)-k(1, 2)-k(0, 3)+k(1, 3))
            assert base == 0 and 4*direct == cross


if __name__ == "__main__":
    check_kernel()
    check_swaps()
    check_graph(6, [(0, 1), (2, 3), (4, 5)])
    check_graph(5, combinations(range(5), 2))
    cycle = [(i, (i+1) % 6) for i in range(6)]
    triangles = [*combinations(range(3), 2), *combinations(range(3, 6), 2)]
    matching = [(i, i+3) for i in range(3)]
    c6 = check_graph(6, cycle)
    c33 = check_graph(6, triangles)
    prism = check_graph(6, triangles + matching)
    k33 = check_graph(6, [(i, j) for i in range(3) for j in range(3, 6)])
    assert c6 != c33 and prism != k33
    assert 0 < 60*c6 + 10*c33 <= 1
    assert 0 < 60*prism + 10*k33 <= 1
    print("One-run masses per labelled graph")
    print("C6", c6, "two triangles", c33, "prism", prism, "K3,3", k33)
    print("Path weights, centred residuals, swap averages and kernel integrals agree.")
