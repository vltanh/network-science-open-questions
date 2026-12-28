"""Independent coefficient and numerical checks for the multigraph fractions."""

from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from math import comb, factorial as fac


def times(a, b, d):
    c = [Q(0)] * (d+1)
    for i, x in enumerate(a[:d+1]):
        for j, y in enumerate(b[:d+1-i]):
            c[i+j] += x*y
    return c


def inverse(a):
    assert a[0] == 1
    b = [Q(1)]
    for i in range(1, len(a)):
        b.append(-sum(a[j]*b[i-j] for j in range(1, i+1)))
    return b


def quotient(q, d):
    """Divide the deformed exponential at q*x by its value at x."""
    den = [q**comb(i, 2)/(fac(i)*(q-1)**i) for i in range(d+1)]
    return times([v*q**i for i, v in enumerate(den)], inverse(den), d)


def moments(q, d):
    h = [Q(1)]
    numbers = [sum(q**i for i in range(k)) for k in range(d+1)]
    for n in range(1, d+1):
        h.append(sum(h[k-1]*h[n-k]*numbers[k] for k in range(1, n+1))/n)
    return h


def integral(p, q):
    """Apply the branch integral to sum p[k] a^k b^(i-k)."""
    i = len(p)-1
    out = [Q(0)] * (i+2)
    for k, v in enumerate(p):
        for j in range(k+1):
            power = i-k+j
            out[power+1] += v*comb(k, j)*q**power*fac(j)*fac(i-k)/fac(power+1)
    return out


def integral_cut(q, depth, d):
    old = [[Q(1)]] + [[Q(0)]*(i+1) for i in range(1, d+1)]
    for _ in range(depth):
        kernel = [integral(p, q) for p in old]
        new = [[Q(1)]]
        for n in range(1, d+1):
            terms = [times(kernel[i], new[n-i-1], n) for i in range(n)]
            new.append([sum(c) for c in zip(*terms, strict=True)])
        old = new
    return [p[-1] for p in old]


def walks(q, cap, d):
    """Restrict the production matrix to heights zero through cap."""
    w = [Q(1)] + [Q(0)]*cap
    ret = [w[0]]
    for _ in range(d):
        w = [sum(w[h]*q**h/fac(k-h+1) for h in range(min(k+2, cap+1)))
             for k in range(cap+1)]
        ret.append(w[0])
    return ret


def discrete_cut(q, cap, d):
    rows = {}
    for h in reversed(range(cap+1)):
        den = [Q(1)] + [Q(0)]*d
        term = [Q(1)]
        for k in range(1, min(d, cap+1-h)+1):
            if k > 1:
                term = times(term, rows[h+k-1], d-k)
            c = q**(k*h+comb(k, 2))/fac(k)
            for j, v in enumerate(term):
                den[j+k] -= c*v
        rows[h] = inverse(den)
    return rows[0]


def weights(h):
    """Extract scalar weights by formal inversion."""
    a = []
    p = h
    while len(p) > 1:
        nxt = [-x for x in inverse(p)[1:]]
        if not nxt[0]:
            assert all(x == 0 for x in nxt)
            break
        a.append(nxt[0])
        p = [x/a[-1] for x in nxt]
    return a


def determinant(a):
    det = Q(1)
    for i, row in enumerate(a):
        pivot = row[i]
        assert pivot > 0
        det *= pivot
        for nxt in a[i+1:]:
            scale = nxt[i]/pivot
            for j in range(i, len(row)):
                nxt[j] -= row[j]*scale
    return det


def gram(h):
    moments = [u for v in h for u in (v, Q(0))]
    ds = [determinant([moments[i:i+n] for i in range(n)]) for n in range(len(h)+1)]
    return [ds[i+1]*ds[i-1]/ds[i]**2 for i in range(1, len(h))]


def scalar_cut(a, d):
    f = [Q(1)] + [Q(0)]*d
    for w in reversed(a):
        f = inverse([Q(1)] + [-w*v for v in f[:-1]])
    return f


def coefficients():
    d = 9
    for q in map(Q, (0, '1/4', '2/3', 1, '5/4')):
        h = moments(q, d)
        if q != 1:
            assert quotient(q, d) == h
        else:
            assert h == [Q((n+1)**n, fac(n+1)) for n in range(d+1)]
        a = weights(h)
        if q:
            assert a == gram(h)
        else:
            assert a == [Q(1)]
        for cap in range(d+1):
            f = discrete_cut(q, cap, d)
            assert f == walks(q, cap, d)
            for row in (f, integral_cut(q, cap, d), scalar_cut(a[:cap], d)):
                assert row[:cap+1] == h[:cap+1]
                assert all(0 <= u <= v for u, v in zip(row, h, strict=True))
    print("Exact series, weighted walks, integral and scalar convergents agree.")


def exponential(x, d):
    return [Q(x)**j/fac(j) for j in range(d+1)]


def excess():
    """Compare log differentiation of the multigraph series with tilted moments."""
    d, r = 10, 9
    direct, h = [], [[Q(1)]]
    gamma = [Q(1, fac(j+1)) for j in range(r+1)]
    power = [Q(1)]
    for n in range(d+1):
        row = [x/fac(n) for x in exponential(Q((n+1)**2, 2), r+d)]
        for j in range(1, n+1):
            block = times(direct[n-j], exponential(Q(j*j, 2), r+d), r+d)
            row = [x-y/fac(j) for x, y in zip(row, block, strict=True)]
        direct.append(row)
        if n:
            poly = [Q(0)]*(comb(n, 2)+1)
            for k in range(1, n+1):
                t = times(h[k-1], h[n-k], len(poly)-1)
                for i, v in enumerate(times(t, [Q(1)]*k, len(poly)-1)):
                    poly[i] += v/n
            h.append(poly)
            power = times(power, gamma, r)
        p = [sum(v*Q(i)**j/fac(j) for i, v in enumerate(h[n])) for j in range(r+1)]
        root = times(power, exponential(Q(n+1, 2), r), r)
        assert row[:n] == [0]*n
        assert row[n:n+r+1] == times(root, p, r)
        for j in range(r+1):
            assert row[n+j]*fac(j) >= Q((n+1)*(n+2), 4)**j
    print("Direct multigraph derivative agrees with the excess coefficients.")


def passage(q, y, cap):
    values = {}
    for i in reversed(range(cap+1)):
        p = total = D(1)
        for k in range(2, cap+2-i):
            p *= values[i+k-1]/k
            total += p
        arg = q**i*y
        root = 1/(1-arg*total)
        values[i] = arg*root
    return root


def numerical():
    with localcontext() as ctx:
        ctx.prec = 70
        e = D(1).exp()
        for cap in (0, 1, 2, 7, 31, 127):
            gap = e-passage(D(1), 1/e, cap)
            assert e/(cap+3) <= gap <= e/(cap+2)
        a = weights(moments(Q(1), 40))
        for cap in (0, 1, 2, 7, 31, 40):
            x = D(1)
            for w in reversed(a[:cap]):
                x = 1/(1-D(w.numerator)/w.denominator*x/e)
            assert 0 < e-x <= 2*D(2).sqrt()*e/(cap+2)
        q = D('0.5')
        def deformed(x):
            return sum(x**i*q**comb(i, 2)/fac(i) for i in range(50))
        for y in (D('-0.35'), D('0.3'), 1/e):
            x = y/(q-1)
            assert abs(passage(q, y, 25) - deformed(q*x)/deformed(x)) < D('1e-55')
    print("Critical error bounds and deformed exponential evaluations passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    coefficients()
    excess()
    numerical()
