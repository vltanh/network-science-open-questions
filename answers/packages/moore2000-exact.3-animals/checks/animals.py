"""Rooted lattice expansions and rational enclosures for uniform shortcuts."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import factorial


@cache
def neighbors(x, k):
    return tuple(x[:i]+(v+h,)+x[i+1:]
                 for i, v in enumerate(x) for h in range(-k, k+1) if h)


def histogram(d, k, m, site):
    """Counts indexed by local size below m and number of failed tests."""
    if min(d, k) < 1 or m < 2:
        raise ValueError("Positive dimension and range, cap at least two")
    root = (0,)*d
    out = Counter()

    def visit(seen, pending, vacant, failures):
        while pending:
            x, pending = pending[-1], pending[:-1]
            if x in seen or x in vacant:
                continue
            if len(seen)+1 < m:
                visit(seen | {x}, pending + neighbors(x, k), vacant, failures)
            failures += 1
            if site:
                vacant = vacant | {x}
        out[len(seen), failures] += 1

    # Each pending entry is one edge from a discovered site.
    visit({root}, neighbors(root, k), set(), 0)
    return out


def capped(table, site, m, p):
    """Probabilities of min(X,m), including vacancies and overflow."""
    p = Q(p)
    if not 0 <= p <= 1:
        raise ValueError("Occupation probability outside [0,1]")
    weights = [1-p if site else Q(0)] + [Q(0)]*(m-1)
    for (j, failures), count in table.items():
        weights[j] += count*p**(j if site else j-1)*(1-p)**failures
    return weights + [1-sum(weights)]


def multipliers(weights, rate, upto=None):
    """Finite size probabilities before multiplication by exp(-n*rate*(1-a0))."""
    if upto is None:
        upto = len(weights)-2
    rate = Q(rate)
    a = weights[:-1]
    if not rate:
        return (a+[Q(0)]*upto)[:upto+1]
    out = [a[0]]
    for n in range(1, upto+1):
        b = [Q(1)]
        for i in range(1, n+1):
            b.append(n*rate*sum(j*a[j]*b[i-j] for j in range(1, min(i+1, len(a))))/i)
        out.append(b[n]/(n*rate))
    return out


def threshold(table, site, m, degree, rho, bits=20):
    """Enclose the shortcut threshold by bisection on rational polynomials."""
    rho = Q(rho)
    if m*rho <= 1:
        raise ValueError("Increase cap until m*rho exceeds one")

    def root(correct):
        lo, hi = Q(0), Q(1)
        for _ in range(bits):
            p = (lo+hi)/2
            a = capped(table, site, m, p)
            f = rho*(1 if site else p)*sum(j*w for j, w in enumerate(a))
            if correct:
                frontier = (degree-2)*m+2
                f += frontier*a[m]*(1 if site else p)
            if f >= 1:
                hi = p
            else:
                lo = p
        return lo, hi

    return root(True)[0], root(False)[1]


def exp_minus(x, order=12):
    """Enclose exp(-x) for a nonnegative rational by summing exp(x)."""
    x = Q(x)
    if x < 0:
        raise ValueError("Exponent argument must be nonnegative")
    order = max(order, 2*int(x)+1)
    partial = term = Q(1)
    for i in range(1, order+1):
        term = term*x/i
        partial += term
    tail = term*x/(order+1)/(1-x/(order+2))
    return 1/(partial+tail), 1/partial


def survival(a, rate, bits=20):
    """Isolate the largest root of x=1-sum_j a[j]*exp(-j*rate*x)."""
    rate = Q(rate)
    if rate < 0 or min(a) < 0 or sum(a) > 1:
        raise ValueError("Need a subprobability law and a nonnegative rate")
    if not rate:
        return 1-sum(a), 1-sum(a)
    if sum(a) == 1 and rate*sum(j*w for j, w in enumerate(a)) <= 1:
        return Q(0), Q(0)

    def value(z):
        total = Q(0)
        for w in reversed(a):
            total = w+z*total
        return total

    lo, hi = Q(0), Q(1)
    while hi-lo > Q(1, 2**bits):
        order = 12
        while True:
            for x in ((lo+hi)/2, (lo+2*hi)/3):
                left, right = exp_minus(rate*x, order)
                if x+value(right) < 1:
                    lo = x
                    break
                if x+value(left) > 1:
                    hi = x
                    break
            else:
                order *= 2
                continue
            break
    return lo, hi


def giant(weights, rate, bits=20):
    """Enclose the giant fraction for a positive usable endpoint intensity."""
    if rate <= 0:
        raise ValueError("A positive usable rate is required")
    return survival(weights, rate, bits)[0], survival(weights[:-1], rate, bits)[1]


def finite_law(weights, rate, upto, bits=20):
    """A componentwise lower vector and a bound on all omitted finite mass."""
    if rate <= 0:
        raise ValueError("A positive usable rate is required")
    g, _ = giant(weights, rate, bits)
    b = multipliers(weights, rate, upto)
    left = exp_minus(rate*(1-weights[0]), max(bits, 12))[0]
    lower = [w*left**n for n, w in enumerate(b)]
    return lower, 1-g-sum(lower)


def support(d, k, m, site, p):
    """Independent connected-support enumeration with internal reliability."""
    root = (0,)*d

    @cache
    def reliable(vertices):
        other = vertices-{root}
        total = Q(1)
        for j in range(len(other)):
            for subset in combinations(other, j):
                u = frozenset(subset) | {root}
                cross = sum(y in vertices-u for x in u for y in neighbors(x, k))
                total -= reliable(u)*(1-p)**cross
        return total

    layer = {frozenset([root])}
    out = [1-p if site else Q(0)]
    for size in range(1, m):
        nxt = set()
        prob = Q(0)
        for vertices in layer:
            perimeter = [y for x in vertices for y in neighbors(x, k) if y not in vertices]
            if site:
                prob += p**size*(1-p)**len(set(perimeter))
            else:
                prob += reliable(vertices)*(1-p)**len(perimeter)
            if size+1 < m:
                nxt.update(vertices|{y} for y in perimeter)
        out.append(prob)
        layer = nxt
    return out + [1-sum(out)]


def implicit(a, rate):
    """Direct truncated substitution, with the exponential constant rescaled out."""
    m = len(a)-1
    def prod(x, y):
        return [sum(x[j]*y[i-j] for j in range(i+1)) for i in range(m)]
    h = [Q(0)]*m
    for _ in range(m):
        t = [Q(0)]*m
        b = [Q(1)] + [Q(0)]*(m-1)
        for j in range(m-1):
            t = [x+rate**j*y/factorial(j) for x, y in zip(t, b)]
            b = prod(b, h)
        b = t = [Q(0)] + t[:-1]
        h = [Q(0)]*m
        for w in a[1:-1]:
            h = [x+w*y for x, y in zip(h, b)]
            b = prod(b, t)
    h[0] = a[0]
    return h


def check():
    for site in (True, False):
        for d, k, m in ((1, 1, 7), (1, 2, 6), (2, 1, 6), (3, 1, 4)):
            table = histogram(d, k, m, site)
            for p in (Q(0), Q(1), Q(2, 5)):
                a = capped(table, site, m, p)
                assert a == support(d, k, m, site, p)
                assert multipliers(a, Q(2, 3)) == implicit(a, Q(2, 3))
                assert multipliers(a, 0) == a[:-1]
                if p == 1:
                    assert a[-1] == 1
            if d == k == 1:
                # Both line thresholds equal 1/3 when rho=3/2.
                lo, hi = threshold(table, site, m, 2, Q(3, 2))
                assert lo <= Q(1, 3) <= hi
        m, rho = (12 if site else 10), Q(4)
        table = histogram(2, 1, m, site)
        lo, hi = threshold(table, site, m, 4, rho, 24)
        p = Q(1, 2)
        a = capped(table, site, m, p)
        rate = rho if site else rho*p
        g, u = giant(a, rate, 30)
        v, err = finite_law(a, rate, 30, 30)
        assert 0 <= err <= Q(1, 1000)
        assert v[0] == a[0]
        print("site" if site else "bond", "threshold", lo, hi, "giant at p=1/2", g, u)
        assert 0 < lo < hi < p
        assert 0 < g <= u <= 1
        if site:
            assert Q("0.1353879") < lo < hi < Q("0.1354504")
            assert Q("0.49535051") < g <= u < Q("0.49535052")
        else:
            assert Q("0.1329404") < lo < hi < Q("0.1334866")
            assert Q("0.99073784") < g <= u < Q("0.99073786")
    print("Lattice and shortcut checks passed.")


if __name__ == "__main__":
    check()
