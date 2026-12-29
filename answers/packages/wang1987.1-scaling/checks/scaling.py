"""Exact margins and first variations of the block scaling examples."""
from fractions import Fraction as Q
from decimal import Decimal as D, getcontext


def margins(n, mask, density, mutual):
    cells = [(i, j) for i in range(n) for j in range(n) if i != j]
    data = {(i, j): int((j - i) % n in (1, n-1, 2, 3)) for i, j in cells}
    assert sum(data[i, j]*data[j, i] for i, j in cells) == mutual*len(cells)
    for key in (lambda i, j: i, lambda i, j: j, mask):
        for k in {key(*p) for p in cells}:
            group = [data[p] for p in cells if key(*p) == k]
            assert sum(group) == density*len(group)
    return cells


def variation(z, weights, d, b, j, ell, denominator, literal=False):
    """Differentiate a weighted array of types at the common fitted law."""
    def avg(y):
        return sum(a*t for a, t in zip(y, weights, strict=True))

    a, c = d-b, 1-2*d+b
    u, v = z[:len(weights)], z[len(weights):]
    t = [-i-2*k for i, k in zip(u, v)]
    for step in range(3):
        p = [i+k for i, k in zip(u, v)]
        q = avg([i+k for i, k in zip(t, v)]) if denominator == 0 else -avg(p)
        de = [-x/d for x in p] if step == 2 else [-avg(p)/d]*len(p)
        df = -q/(1-d)
        exponents = [j]*len(p)
        if literal and step == 2:
            exponents[-1] = 1
        u = [x+b*power*e for x, power, e in zip(u, exponents, de)]
        v = [x+a*j*(e+df)/2 for x, e in zip(v, de)]
        t = [x+c*ell*df for x in t]
        if denominator == step+1:
            correction = avg(u)/(1-b)
    if denominator == 0:
        correction = -(2*avg(v)+avg(t))/(1-b)
    u = [x-avg(u) for x in u]
    v = [x+a*correction for x in v]
    t = [x+c*correction for x in t]
    mass = [x+2*y+k for x, y, k in zip(u, v, t)]
    return ([x-b*r for x, r in zip(u, mass)] +
            [y-a*r for y, r in zip(v, mass)])


def basis(n):
    return [[Q(i == k) for i in range(n)] for k in range(n)]


def matrix(d, b, j, ell, denominator):
    return [variation(z, [Q(1)], d, b, j, ell, denominator) for z in basis(2)]


def check():
    d, b = Q(1, 2), Q(1, 4)
    masks = [lambda i, j: i % 3 == 0 and j % 3 != 0,
             lambda i, j: -1 if i % 3 == j % 3 else i % 3]
    cells = margins(9, masks[0], d, b)
    assert not any(masks[0](i, j) and masks[0](j, i) for i, j in cells)
    margins(9, masks[1], d, b)
    assert all(sum(i % 3 != j % 3 for j in range(9)) == 6 for i in range(9))
    m, x, r = Q(11, 75), Q(4, 75), Q(56, 75)
    e, f = d/(m+x), (1-d)/(x+r)
    assert (m*e**2, x*e*f, r*f) == (Q(11, 12), Q(1, 12), Q(7, 15))
    # Matrices are stored as columns.
    assert matrix(d, b, 1, 1, 2) == [[Q(-1,32), Q(5,96)], [Q(-1,32), Q(23,32)]]
    assert matrix(d, b, 2, 1, 2) == [[Q(1,8), Q(1,8)], [Q(1,8), Q(19,24)]]
    assert matrix(d, b, 1, 1, 0)[1] == [0, Q(17,24)]
    assert matrix(d, b, 2, 1, 0)[1] == [0, Q(19,24)]
    for denominator in (0, 2, 3):
        for z in basis(4):
            def contrasts(v):
                s, t, g, h = v
                return (s-t)/4, (s-t+g-h)/4
            c, a = contrasts(z)
            step = variation(z, [Q(3,4), Q(1,4)], d, b, 2, 1, denominator, True)
            def averages(v):
                s, t, g, h = v
                return (3*s+t)/4, (3*g+h)/4
            u, v = averages(z)
            shift = (u+v)/128 if denominator == 0 else 0
            assert contrasts(step) == (c-Q(7,32)*a-3*shift, Q(11,16)*a-2*shift)
            correction = a/32 if denominator == 3 else 0
            assert averages(step) == (((u+v)/8 if denominator else 0) + 3*correction,
                                      u/8 + 19*v/24 - correction)
    for n, subset in [(11, {0,1,2,4,6}), (19, {0,1,2,3,4,7,9,11,15})]:
        d, b = Q(4,n-1), Q(2,n-1)
        margins(n, lambda i, j: i in subset and j not in subset, d, b)
        if n == 11:
            assert matrix(d,b,1,1,2) == [[Q(-5,288),Q(-133,1728)],
                                         [Q(-5,288),Q(1163,1728)]]
            assert matrix(d,b,2,0,2) == [[Q(121,540),Q(11,90)],
                                         [Q(121,540),Q(157,180)]]
        else:
            assert matrix(d,b,1,1,0)[1] == [0, Q(57649,87808)]
            assert matrix(d,b,2,0,0)[1] == [0, Q(10727,10976)]
    print("Exact margins, singular step and first variations pass.")


def block_test(printed):
    """Numerical illustration of the transverse displacement."""
    getcontext().prec = 62
    t = D('1e-6')
    b, d = D('.25'), D('.5')
    p = [d+t, d-3*t]
    state = [(r*r, r*(1-r), (1-r)**2) for r in p]

    def avg(i):
        return (3*state[0][i]+state[1][i])/4

    for _ in range(360):
        for j in range(3):
            e = d/(avg(0)+avg(1))
            f = d/(1-avg(0)-avg(1) if printed else avg(1)+avg(2))
            updated = []
            for i, (m,x,r) in enumerate(state):
                factor = d/(m+x) if j == 2 else e
                k = 1 if j == 2 and i == 1 else 2
                updated.append((m*factor**k,x*factor*f,r*f))
            state = updated
            if j == 1:
                m2 = avg(0)
        h = b/avg(0)
        g = (1-b)/(1-m2 if printed else 2*avg(1)+avg(2))
        raw = [(m*h,x*g,r*g) for m,x,r in state]
        state = [(m/(m+2*x+r), x/(m+2*x+r), r/(m+2*x+r)) for m,x,r in raw]
        assert min(min(row) for row in state) > 0
    residual = max(abs(m+x-d) for m,x,r in state)
    shift = (state[0][0]-b)/t
    assert residual < D('1e-28') and abs(shift-D('.3')) < D('1e-4')
    print("Printed" if printed else "Mass", "displacement / t =", round(shift, 9))


if __name__ == "__main__":
    check()
    block_test(True)
    block_test(False)
