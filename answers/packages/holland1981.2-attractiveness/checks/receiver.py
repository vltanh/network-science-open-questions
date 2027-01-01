"""Finite checks of projections, likelihood bounds and calibration."""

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
    for k in map(R, range(1, 201)):
        u = 1/k
        error = (u+u/(1+u))/2-(1+u).ln()
        assert u**3/(6*(1+u)**2) <= error <= u**3/(6*(1+u))
        remainder = k*(k+1)*(k+2)*(k+3)*error-(k+3)/6
        assert 0 <= remainder <= R(4)/3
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
        assert abs(mean-1-1/(6*d)) <= 2/d**2
        assert abs(cross/d+1/(6*d**2)) <= 8/d**3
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


def decimal(x):
    return R(x.numerator)/x.denominator


def xlog(x, y):
    return decimal(x)*decimal(y).ln() if x else R(0)


def transport(n, edges, full):
    pairs = list(combinations(range(n), 2))
    assert all(i != j for i, j in edges)
    total = len(edges)
    mutual = sum((i, j) in edges and (j, i) in edges for i, j in pairs)
    t = [F(sum(i == k for i, j in edges), total) for k in range(n)]
    s = ([F(sum(j == k for i, j in edges), total) for k in range(n)]
         if full else [F(1, n)]*n)
    gamma = max(t+s)
    assert gamma <= F(1, 4)
    g = [1-a-b for a, b in zip(t, s)]
    cost = sum(a*b/c for a, b, c in zip(t, s, g))
    z = [[total*a*b for b in s] for a in t]
    h = [[(1+s[i]/g[i]+t[j]/g[j])/(1+cost) for j in range(n)] for i in range(n)]
    assert all(1-2*gamma <= a <= 1+4*gamma for row in h for a in row)
    y = [[z[i][j]*h[i][j] if i != j else F(0) for j in range(n)] for i in range(n)]
    assert list(map(sum, y)) == [a*total for a in t]
    assert list(map(sum, zip(*y))) == [b*total for b in s]
    b = F(mutual)/sum(y[i][j]*y[j][i] for i, j in pairs) if mutual else F(0)
    trials = []
    entropy = R(0)
    bound = R(0)
    for i, j in pairs:
        u, v = y[i][j], y[j][i]
        assert u+v <= F(1, 2) and max(b*u, b*v) <= 1
        m = b*u*v
        cells = [1-u-v+m, u-m, v-m, m]
        assert min(cells) >= 0 and sum(cells) == 1
        trials.append(cells)
        entropy += sum(xlog(p, p) for p in cells)
        for a, c in ((i, j), (j, i)):
            w = z[a][c]
            bound += xlog(y[a][c], w)+decimal(w*((h[a][c]-1)**2-1))
        bound += xlog(m, b)+decimal(m+(u+v)**2/2+(u+v)**3)
    assert sum(p[3] for p in trials) == mutual
    assert entropy <= bound+R('1e-49')
    for a in (F(1, 1000), F(1), F(47)):
        rows = [F(i+1, n) for i in range(n)]
        cols = [F(n-j, 2*n) if full else F(1) for j in range(n)]
        observed = sum(xlog(1, rows[i]*cols[j]) for i, j in edges)+xlog(mutual, a)
        expected = R(0)
        for (i, j), p in zip(pairs, trials):
            x, w = rows[i]*cols[j], rows[j]*cols[i]
            weights = [F(1), x, w, a*x*w]
            den = sum(weights)
            observed -= decimal(den).ln()
            expected += sum(xlog(q, w0/den) for q, w0 in zip(p, weights))
        assert abs(observed-expected) < R('1e-49') and expected <= entropy+R('1e-49')


def sparse():
    for n in (19, 31):
        k = n//2
        matching = {(i, k+i) for i in range(k)}
        cycle = {(i, (i+1) % n) for i in range(n)}
        for edges in (matching, cycle, cycle | {(1, 0)}, cycle | {(1, 0), (3, 2)}):
            for full in (False, True):
                transport(n, edges, full)
    for k in (1, 2, 5, 12, 200, 10000):
        m = R(k)
        alt = -m*m.ln()
        if k > 1:
            alt += m*(m-1)*(1-1/m).ln()
        correction = 2*(alt+m*m.ln()+m)
        assert 1 < correction <= 2
        if k > 1:
            assert correction-1 < 1/m


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    for odds in [(F(1),)*3, (F(1, 20), F(1, 8), F(1, 4)),
                 (F(1, 2), F(1), F(2), F(3), F(4))]:
        for b in (F(1, 3), F(1), F(5)):
            dyads(odds, b)
    gain()
    calibration()
    sparse()
    print("Projection, transport, likelihood and calibration checks passed.")
