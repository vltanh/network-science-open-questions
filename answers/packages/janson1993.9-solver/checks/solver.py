"""Discovery of polynomial diagonals and certification by differential reduction."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import factorial, prod

import sympy as sp


z, V, W, j, d = sp.symbols("z V W j d")
variables = z, V, W, j
WIDTH = 2


def polynomial(expr):
    return sp.Poly(expr, *variables, domain=sp.QQ)


@dataclass(frozen=True)
class Scale:
    numerator: tuple
    lower: tuple
    alpha: Q
    beta: Q

    def linear(self):
        yield self.numerator, 1
        for form in self.lower:
            yield form, -1

    def value(self, r, t):
        ans = self.alpha**r * self.beta**t
        for (a, b), sign in self.linear():
            ans *= Q(factorial(a*r-b*t))**sign
        return ans

    def quotient(self, r, t, dr, dt):
        out = sp.Rational(self.alpha)**(-dr) * sp.Rational(self.beta)**(-dt)
        for (a, b), sign in self.linear():
            start = a*r-b*t
            delta = b*dt-a*dr
            if delta >= 0:
                term = prod(start+k for k in range(1, delta+1))
            else:
                term = sp.Integer(1)/prod(start-k for k in range(-delta))
            out *= sp.sympify(term)**sign
        return out


def observations(equation, height):
    """Evaluate a triangular recurrence with entry (0, 0) equal to one."""
    table = {(0, 0): Q(1)}
    for r in range(1, height+1):
        for t in range(WIDTH*r+1):
            row = equation(Q(r), Q(t))
            total = 0
            for (dr, dt), w in row.items():
                if (dr, dt) != (0, 0):
                    assert dr >= 0 and dt >= 0
                    total += w*table.get((r-dr, t-dt), 0)
            table[r, t] = -Q(total)/row[0, 0]
    return table


def factorials(data, limit):
    """Fit the first two diagonals before interpolating higher degrees."""
    for a in range(1, limit+1):
        for c, e in combinations_with_replacement(range(limit+1), 2):
            f = Scale((a, 0), ((c, 0), (e, 0)), Q(1), Q(1))
            alpha = data[1, 0]/f.value(1, 0)
            if any(data[r, 0] != f.value(r, 0)*alpha**r for r in range(2, 7)):
                continue
            for b, h, k in product(*(range(t//WIDTH+1) for t in (a, c, e))):
                if (c, h) > (e, k):
                    continue
                f = Scale((a, b), ((c, h), (e, k)), alpha, Q(1))
                vals = [data[r, 1]/f.value(r, 1) for r in range(1, 7)]
                slope = vals[1]-vals[0]
                if slope and all(y-x == slope for x, y in zip(vals, vals[1:])):
                    yield Scale(f.numerator, f.lower, alpha, abs(slope)/WIDTH)


def interpolate(data, scale, degree):
    """Recover the constant and first column via Newton differences."""
    columns = [[], []]
    for t in range(degree+1):
        r0 = (t+WIDTH-1)//WIDTH
        y = [data[r, t]/scale.value(r, t) for r in range(r0, r0+t+4)]
        weights = []
        for _ in range(t+1):
            weights.append(y[0])
            y = [b-a for a, b in zip(y, y[1:])]
        if not weights[-1] or any(y):
            return None
        for x, col in enumerate(columns):
            u = Q(x+t, WIDTH)-r0
            s, b = 0, Q(1)
            for i, w in enumerate(weights):
                s += b*w
                b *= (u-i)/(i+1)
            col.append(s)
    return columns


def multiply(a, b):
    return [sum(a[i]*b[k-i] for i in range(k+1)) for k in range(len(a))]


def divide(a, b):
    out = []
    for k, value in enumerate(a):
        out.append((value-sum(out[i]*b[k-i] for i in range(k)))/b[0])
    return out


def infer(columns, max_degree):
    """Fit the multiplier and a first-order algebraic differential equation."""
    g, gv = columns
    v = divide(gv, g)
    w = [k*a for k, a in enumerate(v)]
    one = [Q(1)] + [Q(0)]*(len(g)-1)
    m = sp.Matrix(list(zip(one, v, w)))
    vals = sp.linsolve((m, sp.Matrix(g)))
    if not vals:
        return None
    weights = next(iter(vals))
    if any(x.free_symbols for x in weights):
        return None
    multiplier = sp.expand(sum(c*t for c, t in zip(weights, (1, V, W))))
    powers = {(0, 0): one}
    for n in range(1, max_degree+1):
        for a in range(n+1):
            b = n-a
            powers[a, b] = (multiply(v, powers[a-1, b]) if a
                            else multiply(w, powers[a, b-1]))
        terms, coeffs = [], []
        for a, b in powers:
            for i in range(n+1-a-b):
                terms.append(z**i * V**a * W**b)
                coeffs.append([Q(0)]*i+powers[a, b][:len(g)-i])
        if len(terms)+4 > len(g):
            break
        kernel = sp.Matrix(coeffs).T.nullspace()
        if len(kernel) != 1:
            continue
        f = polynomial(sum(a*b for a, b in zip(terms, kernel[0])))
        f = f.clear_denoms(convert=True)[1].primitive()[1].as_expr()
        if f.diff(W).subs({z: 0, V: 1, W: 0}) < 0:
            f = -f
        return f, multiplier
    return None


def discover(equation, degree=40, limit=8, max_degree=4):
    """Search finite boxes of factorials, multipliers and first-order equations."""
    assert degree >= 5
    data = observations(equation, (degree+WIDTH-1)//WIDTH+degree+3)
    for scale in factorials(data, limit):
        cols = interpolate(data, scale, degree)
        if cols is None:
            continue
        result = infer(cols, max_degree)
        if result is not None:
            yield scale, *result


def no_grid_zeros(f, skip_origin=False):
    """A sufficient test for affine factors on the nonnegative even lattice."""
    const, factors = sp.factor_list(f, j, d)
    if const == 0:
        return False
    for factor, _ in factors:
        p = sp.Poly(factor, j, d, domain=sp.QQ)
        if p.total_degree() != 1:
            return False
        a, b, c = [p.coeff_monomial(t) for t in (j, d, 1)]
        if a < 0:
            a, b, c = -a, -b, -c
        if a <= 0 or b <= 0:
            return False
        for k in range(int(-c/a)+1):
            t = -(a*k+c)/b
            if t >= 0 and t.is_integer and (k+t) % 2 == 0:
                if not (skip_origin and k+t == 0):
                    return False
    return True


def require(test, message):
    if not test:
        raise ValueError(message)


def normalize(equation, scale):
    """Clear the common denominator and validate all lattice boundaries."""
    require(scale.alpha != 0 and scale.beta != 0, "zero scale")
    for (a, b), _ in scale.linear():
        require(a >= WIDTH*b >= 0, "negative factorial index")
    r = (j+d)/WIDTH
    current = equation(r, d)
    require((0, 0) in current, "no diagonal")
    weighted = {}
    for (dr, dt), coefficient in current.items():
        require(min(dr, dt) >= 0, "forward shift")
        coefficient = sp.Poly(coefficient, j, d, domain=sp.QQ).as_expr()
        lag = dt-WIDTH*dr
        quotient = scale.quotient(r, d, dr, dt)
        term = sp.cancel(coefficient*quotient)
        if term:
            weighted[lag, dt] = term
    require((0, 0) in weighted, "zero diagonal")
    denominator = sp.lcm([term.as_numer_denom()[1] for term in weighted.values()])
    require(no_grid_zeros(denominator), "singular denominator")
    result = {}
    for (lag, s), term in weighted.items():
        numerator = sp.cancel(denominator*term)
        for k in range(-lag):
            require(sp.expand(numerator.subs(j, k)) == 0, "unmasked negative column")
        result[lag, s] = sp.Poly(numerator, d, domain=sp.QQ[j])
    diag = result[0, 0].as_expr()
    require(no_grid_zeros(diag, skip_origin=True), "singular diagonal")
    require(diag.subs({j: 0, d: 0}) == 0, "nonhomogeneous origin")
    return result


def certificate(equation, scale, relation, multiplier):
    """Return a polynomial quotient if the differential identity holds."""
    row = normalize(equation, scale)
    origin = {z: 0, V: 1, W: 0}
    a, g = map(polynomial, (relation, multiplier))
    require(not a.degree(j) and not g.degree(j), "column-dependent equation")
    require(relation.subs(origin) == 0, "series has wrong constant")
    require(multiplier.subs(origin) == 1, "multiplier has wrong constant")
    av, aw, az = [relation.diff(x).subs(origin) for x in (V, W, z)]
    require(aw != 0, "singular differential equation")
    require(not ((-av/aw).is_integer and -av/aw > 0), "resonance")
    slope = -az/(av+aw)
    require(slope != 0, "degree drop")

    X, Y, U, N = map(polynomial, (z, V, W, j))
    H = Y*a.diff(W)
    b = -Y*(X*a.diff(z) + U*a.diff(V))

    def T(p):
        return H*(X*p.diff(z)+U*p.diff(V)) + b*p.diff(W)

    height = max(p.degree() for p in row.values())
    offset = max(0, -min(k for k, s in row))
    th = T(H)
    result = polynomial(0)
    for (lag, s), p in row.items():
        jet, part = g, polynomial(0)
        rate = H*(s*H + (N+lag)*U*a.diff(W))
        for k in range(p.degree()+1):
            part += polynomial(p.nth(k))*H**(2*(height-k))*jet
            if k < p.degree():
                jet = H*T(jet) + (rate-2*k*th)*jet
        result += X**s * Y**(lag+offset) * part
    quotient, rem = result.div(a)
    require(rem.is_zero, "differential remainder")
    require(result == a*quotient, "quotient mismatch")
    return slope, row, quotient


def solve(equation, **bounds):
    """Return the first candidate that passes exact polynomial verification."""
    for guess in discover(equation, **bounds):
        try:
            proof = certificate(equation, *guess)
        except ValueError:
            continue
        return guess, proof
    raise ValueError("no certified candidate in the search bounds")


def coefficients(relation, multiplier, degree):
    """Compute the certified series by solving one linear equation per index."""
    origin = {z: 0, V: 1, W: 0}
    av, aw = [relation.diff(x).subs(origin) for x in (V, W)]
    f = [Q(1)] + [Q(0)]*degree
    df = [Q(0)]*(degree+1)

    def evaluate(poly, n):
        one = [Q(1)] + [Q(0)]*n
        out = [Q(0)]*(n+1)
        for (i, a, b), c in sp.Poly(poly, z, V, W, domain=sp.QQ).terms():
            t = one
            for _ in range(a):
                t = multiply(t, f)
            for _ in range(b):
                t = multiply(t, df)
            for k in range(i, n+1):
                out[k] += Q(c)*t[k-i]
        return out

    for n in range(1, degree+1):
        f[n] = -evaluate(relation, n)[n]/Q(av+n*aw)
        df[n] = n*f[n]
    require(not any(evaluate(relation, degree)), "equation mismatch")
    return f, evaluate(multiplier, degree)


def newton(relation, multiplier, degree):
    """Rows in the binomial basis for the polynomial argument j."""
    f, g = coefficients(relation, multiplier, degree)
    f[0] -= 1
    basis = [g]
    for _ in range(degree):
        basis.append(multiply(basis[-1], f))
    return [[basis[k][t] for k in range(t+1)] for t in range(degree+1)]


def exponential_tail(relation):
    """Recognize v[n] = u**n * c! / (n+c)! by the exact support of A."""
    a = sp.Poly(relation, z, V, W, domain=sp.QQ)
    allowed = {(0, 0, 0), (0, 0, 1), (1, 1, 0), (0, 1, 0)}
    if not set(a.monoms()) <= allowed or a.coeff_monomial(W) == 0:
        return None
    c = a.coeff_monomial(V)/a.coeff_monomial(W)
    u = -a.coeff_monomial(z*V)/a.coeff_monomial(W)
    if c.is_integer and c >= 0:
        return int(c), Q(u)
    return None


def trees(relation, degree):
    """Sum ordered trees by height up to the size bound 2*degree-1."""
    expanded = sp.Poly(relation.subs(V, V+1), z, V, W, domain=sp.QQ)
    av, aw = [Q(expanded.coeff_monomial(x)) for x in (V, W)]
    terms = [(i, b, c, Q(q)) for (i, b, c), q in expanded.terms()
             if i or b+c >= 2]
    one = [Q(1)] + [Q(0)]*degree
    u = [Q(0)]*(degree+1)
    for _ in range(2*degree-1):
        w = [i*x for i, x in enumerate(u)]
        layer = [Q(0)]*(degree+1)
        for i, b, c, q in terms:
            ans = one
            for _ in range(b):
                ans = multiply(ans, u)
            for _ in range(c):
                ans = multiply(ans, w)
            for k in range(i, degree+1):
                layer[k] -= q*ans[k-i]
        u = [Q(0)] + [layer[k]/(av+k*aw) for k in range(1, degree+1)]
    u[0] = Q(1)
    return u
