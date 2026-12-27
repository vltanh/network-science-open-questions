"""Exact finite-law values and the circle enclosure of the shift constant."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product


def vectors(points, weights):
    """Use centered coordinates before dividing by the standard deviation."""
    p = [Q(t, sum(weights)) for t in weights]
    center = sum(a*x for a, x in zip(p, points))
    x = [z-center for z in points]
    variance = sum(a*z*z for a, z in zip(p, x))
    assert variance > 0
    generators = []
    for i, j in combinations(range(len(x)), 2):
        a, b = sorted((x[i], x[j]))
        h = 2*p[i]*p[j]*(b-a)
        generators.append((a+b, h, h*(a+b)/2))
    return variance, sorted(generators)


def raw_value(points, weights, check=False):
    """Supremum in (2.16), after variance normalization."""
    var, rows = vectors(points, weights)
    def value(a, b):
        return 4*(a*a/var + b*b/(var*var))

    a, b = sum(x for _, x, _ in rows), sum(y for _, _, y in rows)
    best = value(a, b)
    for _, x, y in rows:
        a -= 2*x
        b -= 2*y
        best = max(best, value(a, b))
    if check:
        brute = max(value(sum(x*s for s, (_, x, y) in zip(signs, rows)),
                          sum(y*s for s, (_, x, y) in zip(signs, rows)))
                    for signs in product((-1, 1), repeat=len(rows)))
        assert best == brute
    return best


def grid(n):
    """Rational unit vectors with the axes included."""
    for i in range(n):
        t = Q(i, n)
        x, y = (1-t*t)/(1+t*t), 2*t/(1+t*t)
        for _ in range(4):
            yield (x, y)
            x, y = -y, x


def circle_value(w, p, directions):
    def score(v):
        return sum(a*b*abs(v[0]*((1-y[1])*x[0] - (1-x[1])*y[0])
                           + v[1]*(x[1]-y[1]))
                   for x, a in zip(w, p) for y, b in zip(w, p))
    return max(map(score, directions))

def enclosure(n):
    """Finite enumeration for B_n. Runtime grows rapidly with n."""
    sites = list(grid(n))
    best = None
    for indices in combinations_with_replacement(range(len(sites)), n*n):
        distinct = sorted(set(indices))
        w = [sites[j] for j in distinct]
        p = [Q(indices.count(j), n*n) for j in distinct]
        if sum(sum(a*x[k] for a, x in zip(p, w))**2 for k in range(2)) > Q(25, n*n):
            continue
        v = circle_value(w, p, sites)
        best = v if best is None else min(v, best)
        if not best:
            break
    assert best is not None
    return best, max(0, best-Q(22, n)), best+Q(44, n)


def tests():
    lo = Q(7548776, 10**7)
    upper = Q(324, 125)
    assert lo**2*(1+lo) < 1 and 4*lo**2 > Q(227936, 100000)
    assert raw_value((-1, 0, 1), (1, 8, 1), True) == upper
    for v in range(1, 21):
        assert raw_value((-7, 11), (v, 1), True) == 4
    for w in product(range(1, 6), repeat=3):
        for a in range(1, 6):
            for b in range(1, 6):
                assert raw_value((-a, 0, b), w, a+b < 5) >= upper
    for w in product(range(1, 4), repeat=4):
        for x in [(-7, -2, 1, 8), (-2, 0, 1, 2), (0, 3, 4, 50)]:
            assert raw_value(x, w, True) >= 4*lo**2
    for x, y, z in product(range(-4, 5), repeat=3):
        squares = [(x-y)**2, (x-z)**2, (y-z)**2]
        assert 2*(max(squares)-min(squares)) >= sum(squares)
    for n in (1, 2, 8, 16):
        sites = list(grid(n))
        assert all(x*x+y*y == 1 for x, y in sites)
        assert len(set(sites)) == 4*n
        # Antipodal horizontal points encode the symmetric unit two-point law.
        assert circle_value(sites[:4:2], [Q(1, 2)]*2, sites) == 1
    assert enclosure(2)[0] == 0
    print("Shift, anchor, atomic-law and circle checks passed.")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--grid", type=int, help="enumerate the rational circle problem for positive N")
    args = parser.parse_args()
    if args.grid is None:
        tests()
    elif args.grid > 0:
        print(*enclosure(args.grid))
    else:
        parser.error("N must be positive")
