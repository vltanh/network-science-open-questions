"""Alternating matching components and the unit growth scale."""

from fractions import Fraction as Q
from math import comb, factorial, prod


def pairings(points):
    if not points:
        yield ()
        return
    for i in range(1, len(points)):
        for rest in pairings(points[1:i]+points[i+1:]):
            yield ((points[0], points[i]),)+rest


def matchings(n):
    for pairs in pairings(tuple(range(n + n % 2))):
        image = list(range(n))
        for i, j in pairs:
            if j != n:
                image[i], image[j] = j, i
        yield image


def theoretical(n, t):
    b = n % 2

    def component(m):
        num = factorial(n)//factorial(n-2*m)
        den = prod((n-1+b-2*j)**2 for j in range(m))
        return Q(num, den)

    ans = sum(component(m) for m in range(1, n//2+1) if t % m == 0)
    if b:
        ans += sum((2*a+1)*component(a)/(n-2*a) for a in range(n//2+1) if t % (2*a+1) == 0)
    return ans


def traces(n, horizon):
    # Conjugation fixes the first matching without changing the trace law.
    u = next(matchings(n))
    traces = [0]*horizon
    count = 0
    for v in matchings(n):
        count += 1
        x = list(range(n))
        for t in range(horizon):
            x = [u[v[i]] for i in x]
            traces[t] += sum(i == j for i, j in enumerate(x))
    for t, total in enumerate(traces, 1):
        assert Q(total, count) == theoretical(n, t)


def coefficient(m, b, i, path=False):
    f = [1] + [0]*i
    for j in range(m):
        prev = f.copy()
        for s in range(1, i+1):
            f[s] += (2*j+1-b)*f[s-1] - (2*j+b)*prev[s-1]
    if path:
        return (2*m+1)*sum(f[j]*(2*m)**(i-1-j) for j in range(i))
    return f[i]


def leading():
    for i in range(1, 9):
        even = Q(comb(2*i, i), 2**i)
        path = Q(comb(2*i-2, i-1), 4**(i-1))
        odd = -Q(2**(i-1), i)*path
        assert odd + path/2 < 0
        for b, use_path, expected in ((0, False, even), (1, False, odd), (1, True, 2**i*path)):
            row = [coefficient(m, b, i, use_path) for m in range(i+4)]
            for _ in range(i):
                row = [y-x for x, y in zip(row, row[1:])]
            assert all(Q(x, factorial(i)) == expected for x in row)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for n in range(1, 12):
        traces(n, 12)
    leading()
    print("Matching components and leading divisor weights agree.")
