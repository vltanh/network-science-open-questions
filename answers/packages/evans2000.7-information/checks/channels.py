"""Exact channel comparisons and numerical checks of Shannon information."""
from fractions import Fraction as F
from itertools import product
from math import log, prod


def normalize(row):
    return {y: F(w, sum(row.values())) for y, w in row.items()}


def law(rows):
    return normalize({x: sum(row.values()) for x, row in rows.items()}), {
        x: normalize(row) for x, row in rows.items()}


def output(a, p):
    return {y: sum(a[x]*p[x][y] for x in a) for y in p[next(iter(a))]}


def information(a, p):
    out = output(a, p)
    return sum(a[x]*w*log(w/out[y]) for x, row in p.items() for y, w in row.items())


def marginals(p):
    Y = next(iter(p.values()))
    return [{x: {z: sum(w for y, w in row.items() if y[i] == z)
                 for z in {y[i] for y in Y}} for x, row in p.items()}
            for i in range(len(next(iter(Y))))]


def separate(p):
    m = marginals(p)
    q = {x: {y: prod(h[x][y[i]] for i, h in enumerate(m)) for y in row}
         for x, row in p.items()}
    assert marginals(q) == m
    return q


def lattice_tests(a, p):
    out = output(a, p)
    association, submodular = True, True
    for row in p.values():
        for y, z in product(row, repeat=2):
            l, r = tuple(map(min, y, z)), tuple(map(max, y, z))
            lhs = row[l]*row[r]
            rhs = row[y]*row[z]
            association &= lhs >= rhs  # MTP2 suffices for association.
            submodular &= lhs*out[y]*out[z] <= rhs*out[l]*out[r]
    return association, submodular


def check(a, p):
    q = separate(p)
    I, J = information(a, p), information(a, q)
    singles = sum(information(a, h) for h in marginals(p))
    assert J <= singles + 1e-12
    if all(lattice_tests(a, p)):
        assert I <= J + 1e-12
    return I, J, singles


def mixed(a, p, x):
    out = output(a, p)
    s = [p[x][y]/out[y] for y in product(range(2), repeat=2)]
    return s[0]*s[3]/(s[1]*s[2])


def binary():
    words = list(product(range(2), repeat=2))
    for cells in product((1, 3), repeat=8):
        a, p = law({x: dict(zip(words, cells[4*x:4*x+4])) for x in range(2)})
        I, J, _ = check(a, p)
        q = separate(p)
        err = 0.
        for x in a:
            ratio = mixed(a, p, x)
            cov = p[x][(1, 1)] - q[x][(1, 1)]
            err += a[x]*cov*log(ratio)
            if ratio <= 1:
                continue
            # A crossed perturbation decreases supermodular order. Keep
            # halving until the violated posterior inequality still fails.
            t = min(p[x].values())/2
            for _ in range(64):
                r = {**p, x: {y: w + (-t if y[0] == y[1] else t)
                              for y, w in p[x].items()}}
                if mixed(a, r, x) > 1:
                    assert marginals(p) == marginals(r)
                    assert information(a, r) < I
                    break
                t /= 2
            else:
                raise AssertionError((p, x))
        assert I-J <= err + 1e-12


def models():
    words = list(product(range(2), repeat=2))
    a, p = law({x: {y: 2**((y[0] == x)+(y[1] == x)+(y[0] == y[1]))
                    for y in words} for x in range(2)})
    assert p[1][(1, 1)] == F(4, 7) and all(lattice_tests(a, p))
    I, J, singles = check(a, p)
    assert I < J < singles

    # Marginalize a zero-field hidden spin touching the target and two outputs.
    def weight(x, y):
        return (3**(y[1] == y[2]))*sum(
            2**(x == h)*3**(y[0] == h)*5**(y[1] == h) for h in range(2))

    a, p = law({x: {y: weight(x, y) for y in product(range(2), repeat=3)}
                for x in range(2)})
    assert all(lattice_tests(a, p))
    check(a, p)

    # Ordered alphabets of different sizes, with attractive output interactions.
    Y = list(product(range(3), range(2), range(3)))
    a, p = law({x: {y: 2**(x*sum(y))*3**(y[0]*y[1]+y[1]*y[2]) for y in Y}
                for x in range(3)})
    assert all(lattice_tests(a, p))
    check(a, p)


def boundaries():
    words = list(product(range(2), repeat=2))
    a, p = law({x: {y: w*(1+sum(y) if x else 3-sum(y))
                    for y, w in zip(words, (1, 3, 3, 1))}
                for x in range(2)})
    assert lattice_tests(a, p) == (False, True)
    I, _, singles = check(a, p)
    assert I > singles

    # Vu-Le's constant-word example in the paper's bibliography.
    a, p = law({x: {y: 1+int(all(u == x for u in y)) for y in product(range(2), repeat=3)}
                for x in range(2)})
    assert lattice_tests(a, p) == (True, False)
    I, _, singles = check(a, p)
    assert I > singles and 3**51 > 2**46 * 5**15

    a, p = law({x: {y: 3**((y[0] == x)+(y[1] != x)) for y in words}
                for x in range(2)})
    assert lattice_tests(a, p) == (True, False)
    assert p == separate(p)
    check(a, p)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without optimization so assertions run")
    binary()
    models()
    boundaries()
    print("Information comparisons, perturbations and examples passed")
