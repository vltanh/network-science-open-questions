"""Size probabilities, with independent finite shortcuts and exact coefficient tests."""
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import comb, exp, factorial


def factors(k, p, phi, upto):
    """Return P(0) and the multipliers of exp(-2*k*phi*p*n) at positive n."""
    p, phi = Q(p), Q(phi)
    if k < 1 or not 0 <= p <= 1 or phi < 0 or upto < 0:
        raise ValueError("Need positive range, a probability and nonnegative rate and order")
    q = 1-(1-p)**k
    a, rate = p*(1-q)**2, 2*k*phi
    return [1-p] + [
        sum((n*rate)**(r-1) / factorial(r) * a**r * q**(n-r) * comb(n+r-1, n-r)
            for r in range(1, n+1))
        for n in range(1, upto+1)]


def law(k, p, phi, upto, digits=35):
    """Numerical site probabilities for sizes zero through upto."""
    with localcontext() as ctx:
        ctx.prec = digits
        def dec(x):
            return Decimal(x.numerator) / x.denominator
        rate = -2*k*Q(phi)*Q(p)
        return [dec(v) * dec(n*rate).exp() for n, v in enumerate(factors(k, p, phi, upto))]


def iteration(k, p, phi, m):
    """Truncated fixed point iteration after rescaling the series variable."""
    q = 1-(1-p)**k
    a = p*(1-q)**2
    rate = 2*k*phi
    def mul(x, y):
        return [sum(x[i]*y[j-i] for i in range(j+1)) for j in range(m+1)]
    b = [Q(0)]*(m+1)
    for _ in range(m):
        # t = z exp(rate*b). Compute the exponential by its differential equation.
        e = [Q(1)]
        for n in range(1, m):
            e.append(rate*sum(i*b[i]*e[n-i] for i in range(1, n+1))/n)
        t = [Q(0)]+e
        power = t
        b = [Q(0)]*(m+1)
        for j in range(1, m+1):
            b = [x+j*a*q**(j-1)*y for x, y in zip(b, power)]
            power = mul(power, t)
    b[0] = 1-p
    return b


@cache
def partitions(n):
    if n == 0:
        return ((),)
    return tuple(p+(t,) for p in partitions(n-1) for t in range(max(p, default=-1)+2))


def distance(i, j, length):
    d = abs(i-j)
    return min(d, length-d)


def merge(labels, i, j):
    u, v = labels[i], labels[j]
    if u == v or min(u, v) < 0:
        return labels
    return tuple(min(u, v) if t == max(u, v) else t for t in labels)


def local(vertices, k, length):
    labels = tuple(i if i in vertices else -1 for i in range(length))
    for i, j in combinations(vertices, 2):
        if distance(i, j, length) <= k:
            labels = merge(labels, i, j)
    return labels


def ring(length, k, p, pgf, distinct=False):
    """Finite probabilities from a count PGF, with or without self-pairs."""
    denominator = length*(length-int(distinct))
    if denominator == 0:
        raise ValueError("No eligible pairs")
    p = Q(p)
    out = [1-p] + [Q(0)]*length
    for n in range(1, length+1):
        for others in combinations(range(1, length), n-1):
            vertices = (0,)+others
            boundary = sum(j not in vertices and
                           any(distance(i, j, length) <= k for i in vertices)
                           for j in range(length))
            free = length - n - boundary
            labels = local(vertices, k, length)
            sizes = list(Counter(labels[i] for i in vertices).values())
            r = len(sizes)
            prob = Q(0)
            for part in partitions(r):
                cross = sum(sizes[i]*sizes[j] for i, j in combinations(range(r), 2)
                            if part[i] != part[j])
                expectation = sum(comb(free, x)*p**x*(1-p)**(free-x) *
                                  pgf(1-Q(2*(n*x+cross), denominator))
                                  for x in range(free+1))
                prob += (-1)**max(part)*factorial(max(part))*expectation
            out[n] += p**n*(1-p)**boundary*prob
    return out


def expose(length, k, p, trials, success, distinct=False):
    """Enumerate occupations and expose independent shortcut proposals directly."""
    pairs = [(i, j) for i, j in product(range(length), repeat=2) if i != j or not distinct]
    out = [Q(0)]*(length+1)
    for flags in product(range(2), repeat=length):
        vertices = tuple(i for i, b in enumerate(flags) if b)
        n = len(vertices)
        dist = {local(vertices, k, length): p**n*(1-p)**(length-n)}
        for _ in range(trials):
            nxt = Counter()
            for labels, mass in dist.items():
                nxt[labels] += mass*(1-success)
                for i, j in pairs:
                    nxt[merge(labels, i, j)] += mass*success/len(pairs)
            dist = nxt
        for labels, mass in dist.items():
            out[labels.count(labels[0]) if flags[0] else 0] += mass
    return out


def singletons():
    """Compare the relative singleton error at k = 1, p = 1/2 and rate = 1."""
    for length in (32, 128, 512):
        for denominator in (length**2, length*(length-1)):
            for pgf in (lambda x: x**(length//2),
                        lambda x: ((1+x)/2)**length,
                        lambda x: exp((x-1)*length/2)):
                ratio = exp(0.5) * sum(comb(length-3, j) * 0.5**(length-3) *
                                       pgf(1-2*j/denominator) for j in range(length-2))
                assert abs(ratio-1) < 3/length


def check():
    singletons()
    for k, p, phi in product((1, 2, 4), (Q(0), Q(1, 5), Q(2, 3), Q(1)), (Q(0), Q(3, 7))):
        direct = factors(k, p, phi, 10)
        assert direct == iteration(k, p, phi, 10)
        q = 1-(1-p)**k
        a = p*(1-q)**2
        assert direct[1:3] == [a, a*(2*q+2*k*phi*a)]
    for length, k in ((1, 1), (2, 2), (4, 1), (5, 2), (6, 1), (7, 2)):
        for trials, phi in ((2, Q(1)), (length*k, Q(1, 3))):
            p = Q(3, 5)
            for distinct in ((False,) if length == 1 else (False, True)):
                direct = ring(length, k, p, lambda t: (1-phi+phi*t)**trials, distinct)
                assert sum(direct) == 1
                assert direct == expose(length, k, p, trials, phi, distinct)
    assert ring(4, 1, 0, lambda t: t) == [1, 0, 0, 0, 0]
    assert ring(4, 1, 1, lambda t: t) == [0, 0, 0, 0, 1]
    assert law(2, 1, 1, 8) == [0]*9
    print("Site series iteration and finite-ring shortcut checks passed.")


if __name__ == "__main__":
    check()
