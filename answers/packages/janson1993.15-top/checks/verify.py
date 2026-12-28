"""Exact coefficient and component-process checks for the top-line law."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, gamma, pi, prod


@lru_cache(None)
def survivor(parts, steps):
    """Stop on the requested increase of excess, or run forever for steps=None."""
    if sum(k == 2 for size, k in parts) > 1:
        return F(0)
    if steps == 0 or len(parts) == 1:
        return F(1)
    total = Counter()
    for i, (a, k) in enumerate(parts):
        # Rank zero is a tree, one is unicyclic, two includes higher ranks.
        if steps is not None or k < 2:
            new = parts[:i] + parts[i+1:] + ((a, min(2, k+1)),)
            total[tuple(sorted(new)), k > 0] += a*a
        for j, (b, l) in enumerate(parts[:i]):
            remaining = parts[:j] + parts[j+1:i] + parts[i+1:]
            new = remaining + ((a+b, min(2, k+l)),)
            total[tuple(sorted(new)), min(k, l) > 0] += 2*a*b
    return sum(weight*survivor(q, None if steps is None else steps-gain)
               for (q, gain), weight in total.items()) / sum(total.values())


def rising(p, k):
    return prod(p+j for j in range(k))


@lru_cache(None)
def extract(n, r, v, p):
    """Tree substitution in Phi_n applied to exp(U) w^r t^v (1-t)^(-p)."""
    result = F(0)
    for trees in range(n-v+1):
        m = n+r-trees
        if not m:
            continue
        rem = n-v-trees
        value = sum(comb(trees, i)*F(-1, 2)**i * F(n**j, factorial(j))
                    * rising(p-1, rem-i-j)/factorial(rem-i-j)
                    for i in range(min(trees, rem)+1)
                    for j in range(rem-i+1))
        result += value * F(2**(m-1)*factorial(m-1)*factorial(n),
                            n**(2*m)*factorial(trees))
    return result


def q(n, r, v):
    return extract(n, r, v, r+v+F(3, 2))


def coefficients(r, v):
    m = r+v
    return (F(v*v), v*(m+F(3, 2)) + (v+1)*(m+F(1, 2)),
            (m+F(1, 2))*(m+F(5, 2)))


def test_moments(n):
    for r in range(1, n+1):
        for v in range(n+1):
            m = r+v
            p = m+F(3, 2)
            a, b, c = coefficients(r-1, v+1)
            weights = [F(rising(p, k), factorial(k))*extract(n, r, v+k, F(0))
                       for k in range(n-v+1)]
            assert min(weights) >= 0
            for j in range(4):
                term = sum(w*prod(k-i for i in range(j))
                           for k, w in enumerate(weights))
                assert term == q(n, r, v+j)*rising(p, j)
            assert 2*m*(n-v)*q(n, r, v) == (
                (2*m*(v+p)+a)*q(n, r, v+1)
                + (2*m*p+b)*q(n, r, v+2) + c*q(n, r, v+3))
            if n >= 4*r and 1 <= v <= 2*r:
                assert n*q(n, r, v-1)**3 <= 1050**3*m*q(n, r, v)**3


def test_law(n, stop):
    initial = ((1, 0),)*n
    true_limit = survivor(initial, None)
    e = h = {0: F(1)}
    s = leading = F(1)
    local = absolute = F(0)
    for r in range(stop):
        e1, h1 = Counter(), Counter()
        lost = F(0)
        for v in e:
            flux = F(0)
            for j, term in enumerate(coefficients(r, v)):
                if not term:
                    continue
                u = v+j
                cut = (0, F(1, 2), F(5, 4))[j] if r else 0
                e1[u] += e[v]*term/(2*(r+1+u))
                h1[u] += h[v]*(term-cut)/(2*(r+1+u))
                flux += term*q(n, r+1, u)
                lost += h[v]*cut*q(n, r+1, u)
            assert flux == (2*(r+v)*q(n, r, v) if r else 1)
        e, h = e1, h1
        t = r+1
        assert sum(2*(t+v)*e[v]*q(n, t, v) for v in e) == 1
        if r:
            a = F(5, (6*r+1)*(6*r+5))
            local += abs(lost-a*s)
            absolute += abs(lost-a*leading)
            leading *= 1-a
        s -= lost
        assert s == sum(2*(t+v)*h[v]*q(n, t, v) for v in h)
        assert s == survivor(initial, t) and s >= true_limit
        assert abs(s-leading) + absolute <= 2*local
        assert leading == h[2*t]/e[2*t]
        factor = prod(F(3*i-1, 3*i) for i in range(1, t))
        delta = h[2*t-1]/h[2*t] - e[2*t-1]/e[2*t]
        assert delta == F(factor, 10)-F(t, (3*t-1)*(6*t-1))
    return true_limit


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for n in range(1, 9):
        test_moments(n)
        exact = test_law(n, n+3)
        if n == 1:
            assert exact == 1
        if n == 2:
            assert exact == F(139, 144)
    print("Exact coefficient recurrences, moment identities and stopped laws passed.")
    print("n    probability    scaled relative difference")
    for n in (1, 2, 4, 8, 12, 16):
        exact = survivor(((1, 0),)*n, None)
        scaled = (float(exact)/(5*pi/18)-1)*n**(1/3)
        print(f"{n:2}   {float(exact):.10f}   {scaled:.10f}")
    print("Relative asymptotic coefficient", (3/2)**(1/3)/(10*gamma(2/3)))


if __name__ == "__main__":
    main()
