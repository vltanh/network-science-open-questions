"""Exact local enumeration, formal coefficients and numerical saddle estimates."""
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from math import comb, exp, factorial, pi, sqrt


def adjacent(v):
    x, y = v
    return ((x+1, y), (x-1, y), (x, y+1), (x, y-1))


def local(p, site, upto):
    """Enumerate the square lattice probabilities through a finite order exactly."""
    p = Q(p)
    if not (0 <= p <= 1 and upto >= 1):
        raise ValueError("Need a probability and a positive order")
    out = [1-p if site else Q(0)] + [Q(0)]*upto
    stack = [({(0, 0)}, set(), p if site else Q(1))]
    while stack:
        seen, blocked, mass = stack.pop()
        test = next(((v, v if site else (u, v))
                     for u in sorted(seen) for v in adjacent(u)
                     if v not in seen and (v if site else (u, v)) not in blocked), None)
        if test is None:
            out[len(seen)] += mass
            continue
        v, label = test
        stack.append((seen, blocked | {label}, mass*(1-p)))
        if len(seen) < upto:
            stack.append((seen | {v}, blocked, mass*p))
    return out


def diagonal(f, rate):
    """Coefficients with the common exponential exp(-n*rate*sum(f[1:])) removed."""
    out = [f[0]]
    for n in range(1, len(f)):
        a = [Q(1)]
        for j in range(1, n+1):
            a.append(n*rate*sum(i*f[i]*a[j-i] for i in range(1, j+1))/j)
        out.append(a[n]/(n*rate))
    return out


def implicit(f, rate):
    """Truncated substitution in F(z exp(rate*H)), ignoring the constant term."""
    m = len(f)
    def product(a, b):
        return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(m)]
    h = [Q(0)]*m
    for _ in range(m):
        t = [Q(0)]*m
        power = [Q(1)] + [Q(0)]*(m-1)
        for j in range(m-1):
            t = [x+rate**j*y/factorial(j) for x, y in zip(t, power)]
            power = product(power, h)
        t = [Q(0)] + t[:-1]
        power = t
        h = [Q(0)]*m
        for weight in f[1:]:
            h = [x+weight*y for x, y in zip(h, power)]
            power = product(power, t)
    h[0] = f[0]
    return h


def finite_mass(f, rate, n):
    """Compute a size probability for a normalized finite local distribution."""
    with localcontext() as ctx:
        ctx.prec = 42
        def dec(value):
            return Decimal(value.numerator) / value.denominator
        z = n*dec(rate)
        a = [(-z*dec(sum(f[1:]))).exp()]
        weights = [j*dec(value) for j, value in enumerate(f)]
        for i in range(1, n+1):
            a.append(z*sum(weights[j]*a[i-j] for j in range(1, min(i+1, len(f))))/i)
        return float(a[n]/z)


def saddle(f, rate):
    def cumulant(t, order):
        return float(rate)*sum(float(w)*j**order*exp(t*j) for j, w in enumerate(f) if j)
    lo, hi = -2, 2
    assert cumulant(lo, 1) < 1 < cumulant(hi, 1)
    for _ in range(60):
        t = (lo+hi)/2
        if cumulant(t, 1) < 1:
            lo = t
        else:
            hi = t
    return t, t-cumulant(t, 0)+cumulant(0, 0), cumulant(t, 2)


def comparison(f):
    # This is a bounded example law, conditional on the local size cap.
    f = [x/sum(f) for x in f]
    threshold = 1/sum(j*w for j, w in enumerate(f))
    for multiplier in (Q(4, 5), Q(1), Q(6, 5)):
        rate = threshold*multiplier
        t, decay, variance = saddle(f, rate)
        assert (1-multiplier)*t >= 0
        if multiplier == 1:
            assert abs(decay) < 1e-14
        else:
            assert decay > 0
        errors = []
        for n in (64, 256, 1024):
            exact = finite_mass(f, rate, n)
            estimate = exp(-n*decay)/(float(rate)*n*sqrt(2*pi*variance*n))
            errors.append(abs(exact/estimate-1))
        print(f"intensity ratio {float(multiplier):.1f}, relative errors", *errors)
        assert errors[-1] < 0.002 and errors[-1] < errors[0]


def singletons(site):
    p, phi = 0.25, 0.25
    beta = 1 if site else p
    rate = 4*phi*beta
    for length in (6, 10, 18):
        size = length**2
        count = int(2*phi*size)
        for pgf in (lambda z: (1-beta+beta*z)**count,
                    lambda z: (1-phi*beta+phi*beta*z)**(2*size),
                    lambda z: exp(rate*size*(z-1)/2)):
            for pairs in (size**2, size*(size-1)):
                def avoid(x):
                    return pgf(1-2*x/pairs)
                if site:
                    m = size-5
                    prob = sum(comb(m, x)*p**x*(1-p)**(m-x)*avoid(x) for x in range(m+1))
                else:
                    prob = avoid(size-1)
                assert abs(prob*exp(rate*(p if site else 1))-1) < 3/size


def check():
    p = Q(1, 5)
    for site in (False, True):
        singletons(site)
        for z in (Q(0), Q(1)):
            assert local(z, site, 3) == [1-z if site else 0, 0 if site else 1-z, 0, 0]
        f = local(p, site, 6)
        root = p if site else Q(1)
        assert f[1] == root*(1-p)**4
        assert f[2] == 4*root*p*(1-p)**6
        assert f[3] == root*p*p*(6*(1-p)**8 + 12*(1-p)**(7 if site else 8))
        for rate in (Q(1, 5), Q(1), Q(7, 3)):
            assert diagonal(f, rate) == implicit(f, rate)
        print("Site" if site else "Bond")
        comparison(f)
    print("Square lattice coefficients and cutoff checks passed.")


if __name__ == "__main__":
    check()
