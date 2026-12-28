"""Reproduce the discovery, certificates, independent samples and rejection tests."""

from fractions import Fraction as Q
from math import factorial

from inputs import plain, primed
from solver import (Scale, V, W, certificate, coefficients, d, exponential_tail,
                    j, newton, no_grid_zeros, normalize, solve, trees, z)


def raw(height, signed):
    """The coupled equations, including the auxiliary entry d = 2r+1."""
    result = {(0, 0): Q(1)}
    for r in range(1, height+1):
        a = {}
        for i in range(2*r):
            a[i] = (3*r-Q(5, 2)-i)*result.get((r-1, i), 0)
            b = -(3*r-Q(3, 2)-i) if signed else 2*r-1-i
            a[i] += b*result.get((r-1, i-1), 0)
        if r == 1:
            assert a[1] == (-Q(1, 2) if signed else 0)
        for i in range(2*r+1):
            t = (3*r-Q(1, 2)-i)*a.get(i, 0)
            if signed:
                t -= (3*r+Q(1, 2)-i)*a.get(i-1, 0)
                t += 2*(2*r+1-i)*result.get((r, i-1), 0)
            else:
                t += (2*r-i)*a.get(i-1, 0)
            result[r, i] = t/(6*r-2*i)
    return result


def evaluate(row, x):
    ans, b = 0, Q(1)
    for i, c in enumerate(row):
        ans += c*b
        b *= (x-i)/(i+1)
    return ans


def reject(reason, fn, *args):
    try:
        fn(*args)
    except ValueError as exc:
        assert str(exc) == reason, exc
        return
    raise AssertionError(reason)


def main():
    assert no_grid_zeros((3*j+d-1)*(3*j+d-3))
    assert not no_grid_zeros((3*j+d-1)*(3*j+d-2))
    assert not no_grid_zeros(j+d) and no_grid_zeros(j+d, skip_origin=True)
    neutral = Scale((0, 0), ((0, 0), (0, 0)), Q(1), Q(1))
    reject("unmasked negative column", normalize,
           lambda r, t: {(0, 0): r, (1, 0): 1}, neutral)
    reject("singular diagonal", normalize, lambda r, t: {(0, 0): r*(r-1)}, neutral)

    height = 14
    for name, eq in (("ordinary", plain), ("primed", primed)):
        signed = eq is primed
        (scale, a, g), (u, row, quotient) = solve(eq)
        assert scale == Scale((6, 2), ((2, 1), (3, 1)), Q(1, 288), Q(3))
        assert u == (-1 if signed else 1)
        assert max(p.degree() for p in row.values()) == 3
        assert quotient.total_degree() == (28 if signed else 11)
        print(name, "scale", scale, "slope", u, "relation", a, "multiplier", g)
        if not signed:
            assert exponential_tail(a) == (3, Q(4))
        f, _ = coefficients(a, g, 2*height)
        assert trees(a, 0) == [1]
        assert trees(a, 9) == f[:10]
        polynomials = newton(a, g, 2*height)
        for i, p in enumerate(polynomials):
            assert p[-1] == u**i
            if i > 0:
                root = -Q(i, 3)-1 if signed else Q(0)
                assert evaluate(p, root) == 0
            if not signed:
                assert f[i] == Q(6*4**i, factorial(i+3))
        for (r, i), value in raw(height, signed).items():
            base = scale.value(r, i)
            assert base*evaluate(polynomials[i], Q(2*r-i)) == value
        reject("differential remainder", certificate, eq, scale, a+z**6, g)
        reject("differential remainder", certificate, eq, scale, a, g+z)
        reject("resonance", certificate, eq, scale, W-V+1+z, g)

        def reweighted(r, i):
            return {(t, s): c*2**t*5**s for (t, s), c in eq(r, i).items()}

        (other, b, h), _ = solve(reweighted)
        assert (other.alpha, other.beta) == (2*scale.alpha, 5*scale.beta)
        assert (a, g) == (b, h)
        print(name, "exact quotient, coupled recurrence, trees, roots and controls passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions to run the checks")
    main()
