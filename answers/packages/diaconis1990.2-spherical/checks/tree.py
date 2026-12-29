"""Check tree level kernels with rational arithmetic and spectral sums numerically."""

from fractions import Fraction as F
from math import cos, pi, sin, sqrt


def kernel(p, r, d):
    K = [[F(0)]*(d+1) for _ in range(d+1)]
    for j, row in enumerate(K):
        row[j] = r
        if j < d:
            row[j+1] = (1-r)*(p if j else 1)
        if j:
            row[j-1] = (1-r)*(1-p if j < d else 1)
        assert sum(row) == 1
    return K


def evolve(K, n):
    q = [F(1)] + [F(0)]*(len(K)-1)
    for _ in range(n+1):
        yield q
        q = [sum(x*y for x, y in zip(q, col)) for col in zip(*K)]


def solve(K, y, z):
    # Solve (I-zK)x=y for a discounted terminal value.
    A = [[F(i == j)-z*x for j, x in enumerate(row)]+[v]
         for i, (row, v) in enumerate(zip(K, y))]
    for i, row in enumerate(A):
        A[i] = [u/row[i] for u in row]
        for j in range(len(A)):
            if j != i:
                coef = A[j][i]
                A[j] = [u-coef*v for u, v in zip(A[j], A[i])]
    return [row[-1] for row in A]


def B(p, x, n):
    u, v = F(1), x/p
    for _ in range(n):
        u, v = v, (x*v-(1-p)*u)/p
    return u


def discounted_passage(p, r, i, z):
    K = kernel(p, r, i+1)
    K[0] = [F(0)]*(i+2)
    K[-1] = [F(0)]*(i+2)
    return solve(K, [0]*(i+1)+[1], z)[i]


def stationary(p, r, d, z):
    K = kernel(p, r, d)
    w = [F(1)]
    for i in range(d):
        w.append(w[-1]*K[i][i+1]/K[i+1][i])
    return (1-z)*solve(K, [0]*d+[1], z)[0]*sum(w)/w[-1]


def verify_moments(m, p, r, d):
    rho = 2*sqrt(p*(1-p))
    gamma = F(m-1, 2*(m**d-1)) if m > 1 else F(1, 2*d)
    rule = [(1, gamma), (-1, gamma)]
    for j in range(1, d):
        theta = j*pi/d
        x = rho*cos(theta)
        rule.append((x, 2*p/d*sin(theta)**2/(1-x**2)))
    finite = evolve(kernel(p, r, d), 2*d)
    deep = evolve(kernel(p, r, d+1), 2*d)
    for n, (q, u) in enumerate(zip(finite, deep)):
        v = sum(weight*(r+(1-r)*x)**n for x, weight in rule)
        assert abs(float(q[0])-v) < 2e-12
        if n < 2*d:
            assert q[0] == u[0]
        else:
            assert q[0]-u[0] == (1-r)**(2*d)*p**d*(1-p)**(d-1)


def verify_transforms(p, r, z):
    x = (1/z-r)/(1-r)
    product = F(1)
    previous = None
    for d in range(1, 9):
        measured = stationary(p, r, d, z)
        assert measured == 2/(x+1)*B(p, 1, d-1)/B(p, x, d-1)
        if previous is not None:
            good = discounted_passage(p, r, d-1, F(1))
            product *= good
            assert measured*good == previous*discounted_passage(p, r, d-1, z)
        previous = measured
        a = (1-p)/p
        assert product == ((1-a)/(1-a**d) if a != 1 else F(1, d))


def first_hit(p, r, i, kill):
    # State k represents position -k. Stop on reaching 1 or the lower barrier.
    q = {0: F(1)}
    for _ in range(2*i+1):
        yield q[0]*(1-r)*p
        v = {}
        for k, mass in q.items():
            for j, prob in ((k, r), (k-1, (1-r)*p), (k+1, (1-r)*(1-p))):
                if j >= 0 and (not kill or j < i):
                    v[j] = v.get(j, F(0)) + mass*prob
        q = v


def verify_detection(p, r, i):
    ordinary = list(first_hit(p, r, i, False))
    successful = list(first_hit(p, r, i, True))
    assert ordinary[:-1] == successful[:-1]
    assert ordinary[-1]-successful[-1] == ((1-r)*(1-p))**i*((1-r)*p)**(i+1)
    R = float(r)+float(1-r)*2*sqrt(p*(1-p))
    assert float(1-sum(ordinary[:-1])) <= R**(2*i)+1e-14


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for m in (1, 2, 4, 23):
        p = F(m, m+1)
        for r in (F(0), p/(1+p), F(1, 2), F(19, 20)):
            for d in (1, 2, 3, 7, 10):
                verify_moments(m, p, r, d)
                verify_detection(p, r, d)
            if r > 0:
                for z in (F(1, 4), F(4, 5), F(99, 100)):
                    verify_transforms(p, r, z)
        r = p/(1+p)
        K = kernel(p, r, 1)
        assert K[0][1]+K[1][0] > 1
        M = kernel(p, r, 4)
        assert max(M[j][j+1]+M[j+1][j] for j in range(4)) == 1
    print("Return moments, spectral weights, passage transforms and detection checks passed.")
