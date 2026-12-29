"""Certified enclosures for the critical-window mean. Run without -O."""

from fractions import Fraction as Q
from flint import arb, ctx

ctx.prec = 448
LIMIT = 320


def ball(q):
    return arb(q.numerator) / q.denominator


def coefficients(n):
    e, c, m = [Q(1)], [Q(0)], [Q(0)]
    for r in range(1, n+1):
        e.append(e[-1]*Q((6*r-5)*(6*r-1), 24*r))
        c.append(e[r]-sum(Q(j, r)*c[j]*e[r-j] for j in range(1, r)))
        m.append(sum(c[j]*e[r-j] for j in range(1, r+1))/e[r])
        assert (m[r] > m[r-1]) if r <= 3 else (m[r] < m[r-1])
        assert 0 < c[r] <= e[r]
    assert m[:4] == [0, 1, Q(82, 77), 1+Q(1130, 17017)]
    assert (m[3]-1)*e[3]*15**3*16/(3*7*11*15) == Q(70625, 66528)
    return list(map(ball, e)), list(map(ball, m))


E, M = coefficients(LIMIT)


def base(y, x):
    """Evaluate equation (10.2) in residue classes modulo three."""
    assert Q(1, 2) <= y <= Q(5, 2) and 0 <= x <= 4
    b = arb(3).root(3)**2*x/2
    value = arb(0)
    for j in range(3):
        z = ball((y+1-2*j)/3)
        term = b**j * z.rgamma() / (2 if j == 2 else 1)
        for k in range(j, 480, 3):
            value += term
            term *= b**3*(z-1)*(z-2)/((k+1)*(k+2)*(k+3))
            z -= 2
        # For k >= 480 the subsequent absolute ratio is below 1/2.
        value += arb(0, 2*abs(term))
    return (-x**3/6).exp()*value / arb(3).root(6)**int(2*(y+1))


def mean(x):
    x = ball(Q(x))
    a = [base(Q(i, 2), x) for i in (1, 3, 5)]
    for j in range(3, 3*LIMIT+1):
        a.append((x*a[j-2]+a[j-3]) / (arb(j)-arb(3)/2))
    norm = (2*arb.pi()).sqrt()
    p = [norm*e*a[3*r] for r, e in enumerate(E)]
    assert all(t > 0 for t in p)
    tail = 1-sum(p)
    assert tail < arb("1e-30") and tail > -arb("1e-70")
    value = sum(m*t for m, t in zip(M, p))
    return value + arb(0, 2*abs(tail)), p[:3]

def verify():
    left, _ = mean('2.52511707')
    right, _ = mean('2.52511708')
    assert left < 1 < right
    a, p = mean('2.96617687')
    b, q = mean('2.96617688')
    c, _ = mean('2.9661768706')
    assert a < c and b < c
    # Only positive increments can increase the mean above the left endpoint.
    upper = a + sum((M[i+1]-M[i])*sum(p[j]-q[j] for j in range(i+1))
                    for i in range(3))
    assert c > ball(Q('1.00966604')) and upper < ball(Q('1.00966605'))
    for name, value in zip(('crossing left', 'crossing right', 'peak left',
                            'peak right', 'peak interior', 'peak upper'),
                           (left, right, a, b, c, upper)):
        print(name, value.str(29))


if __name__ == "__main__":
    verify()
