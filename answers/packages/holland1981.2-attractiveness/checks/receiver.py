"""Independent finite checks of projections, deviance reduction and calibration."""

from decimal import Decimal as R, getcontext
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial

getcontext().prec = 55


def transpose(m):
    return list(zip(*m))


def multiply(a, b):
    cols = transpose(b)
    return [[sum(x*y for x, y in zip(row, col, strict=True))
             for col in cols] for row in a]


def inverse(a):
    n = len(a)
    t = [list(row) + [F(i == j) for j in range(n)] for i, row in enumerate(a)]
    for i in range(n):
        assert t[i][i] > 0
        t[i] = [x / t[i][i] for x in t[i]]
        for j in range(n):
            if j != i:
                t[j] = [x-t[j][i]*y for x, y in zip(t[j], t[i])]
    return [row[n:] for row in t]


def fit(design, cov):
    gram = multiply(transpose(design), multiply(cov, design))
    return multiply(multiply(design, inverse(gram)), transpose(design))


def dyads(odds, b):
    n = len(odds)
    arcs = [(u, v) for i, j in combinations(range(n), 2) for u, v in [(i, j), (j, i)]]
    h = len(arcs)
    cov = [[F(0)]*h for _ in range(h)]
    mutual = [F(0)]*h
    variance = lower = F(0)
    events = []
    for k in range(0, h, 2):
        i, j = arcs[k]
        x, y = odds[i], odds[j]
        w = (F(1), x, y, b*x*y)
        p = [u/sum(w) for u in w]
        lower += min(p)/4
        variance += p[3]*(1-p[3])
        mu = (p[1]+p[3], p[2]+p[3])
        outcomes = [(prob, (F(u)-mu[0], F(v)-mu[1]))
                    for prob, (u, v) in zip(p, [(0, 0), (1, 0), (0, 1), (1, 1)])]
        events.append(outcomes)
        for i in range(2):
            mutual[k+i] = p[3]*(1-mu[i])
            for j in range(2):
                cov[k+i][k+j] = sum(prob*z[i]*z[j] for prob, z in outcomes)
    mats = []
    for receivers in (0, n-1):
        design = [[F(i == k) for k in range(n)] + [F(j == k) for k in range(receivers)]
                  for i, j in arcs]
        m = fit(design, cov)
        assert multiply(multiply(m, cov), m) == m
        v = multiply([mutual], multiply(m, transpose([mutual])))[0][0]
        assert variance-v >= lower > 0
        mats.append(m)
    delta = [[x-y for x, y in zip(full, row)] for full, row in zip(*mats[::-1])]
    proj = multiply(delta, cov)
    assert multiply(proj, proj) == proj
    assert sum(row[k] for k, row in enumerate(proj)) == n-1
    if n == 3:
        expectation = F(0)
        for state in product(*events):
            prob = F(1)
            z = []
            for mass, coords in state:
                prob *= mass
                z.extend(coords)
            expectation += prob*multiply([z], multiply(delta, transpose([z])))[0][0]
        assert expectation == n-1


def dev(d, y):
    return 2*(y*(y/d).ln()-y+d) if y else 2*d


def gain():
    for data in product(range(3), repeat=6):
        rows = [R(sum(data[i:i+2])) for i in (0, 2, 4)]
        total = sum(rows)
        if not total:
            continue
        cols = [R(data[i]+data[j]) for i, j in ((2, 4), (0, 5), (1, 3))]
        table = iter(data)
        direct = R(0)
        for i, u in enumerate(rows):
            for j, v in enumerate(cols):
                count = next(table) if i != j else 0
                null, full = u/3, u*v/total
                direct += 2*(null-full)
                if count:
                    direct += 2*count*(full/null).ln()
        for d in map(R, ('0.45', '1', '7.2')):
            rhs = sum(dev(d, v) for v in cols) - dev(3*d, total)
            assert abs(rhs-direct) < R('1e-48')


def calibration():
    for x, bound in [(F(799, 1000), F(20, 9)), (F(6932, 10000), 2), (F(3, 2), F(40, 9))]:
        assert sum(x**k/factorial(k) for k in range(7)) > bound
    assert sum(F(-1, 2)**k/factorial(k) for k in range(6)) > F(606, 1000)
    for x, bound in [(F(1, 3), F(693, 1000)), (F(1, 2), F(109, 100))]:
        assert 2*sum(x**k/k for k in (1, 3, 5, 7)) > bound
    for d in map(R, ('0.45', '0.5', '3', '25', '100', '1000')):
        mass = (-d).exp()
        mean = second = cross = size = norm = R(0)
        for y in map(R, range(int(5*d)+180)):
            v = dev(d, y)
            norm += mass
            mean += mass*v
            second += mass*v*v
            cross += mass*v*(y-d)
            size += mass*(y+1).ln()
            mass *= d/(y+1)
        assert abs(norm-1) < R('1e-48')
        assert abs(mean-2*d*(size-d.ln())) < R('1e-45')
        var = second-mean**2
        adjusted = var-cross**2/d
        assert 0 < adjusted <= var
        if d == R('0.45'):
            assert mean < 1 and var < 2
        if d == R('0.5'):
            assert mean > 1 and var < 2
        if d >= 100:
            assert abs(d*(mean-1)-R(1)/6) < 1/d
        print(f"d={d}  mean={mean:.9f}  variance={var:.9f}  adjusted={adjusted:.9f}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    for odds in [(F(1),)*3, (F(1, 20), F(1, 8), F(1, 4)),
                 (F(1, 2), F(1), F(2), F(3), F(4))]:
        for b in (F(1, 3), F(1), F(5)):
            dyads(odds, b)
    gain()
    calibration()
    print("Dyad geometry, column gains and calibration checks passed.")
