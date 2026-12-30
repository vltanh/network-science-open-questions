"""Finite Metropolis experiments for the cut bounds, with rational transition laws."""

from fractions import Fraction as F
from itertools import combinations
from math import ceil, exp, isqrt, log, log1p, prod


def matrix(edges, h, q, absorb=True):
    """Uniform proposal and q = exp(-beta). State zero is the designated target."""
    p = []
    for x, row in enumerate(edges):
        out = {x: F(1)}
        if x or not absorb:
            for y in row:
                move = q ** max(0, h[y] - h[x]) / len(row)
                out[y] = move
                out[x] -= move
        assert min(out.values()) >= 0 and sum(out.values()) == 1
        p.append(out)
    return p


def act(steps, v, pay):
    for p in reversed(steps):
        pay = {x: sum(a * pay.get(y, F()) for y, a in p[x].items()) for x in v}
    return pay


def subsets(b):
    for i in range(1, len(b) + 1):
        yield from map(set, combinations(sorted(b), i))


def loss(p, x, a):
    return sum((c for y, c in p[x].items() if y not in a), F())


def weight(b, h, q):
    cap = max(h[x] for x in b)
    return {x: q ** (h[x] - cap) for x in b}


def boundary(w, p, a):
    return sum(w[x] * loss(p, x, a) for x in a)


def expansion(w, p, b):
    return min(boundary(w, p, a) / sum(w[x] for x in a) for a in subsets(b))


def sqrt_upper(r, unit=10**9):
    k = isqrt((r * unit**2).__floor__()) + 1
    assert F(k * k, unit**2) >= r
    return F(k, unit)


def schedule(edges, h, stages):
    v = set(range(len(h)))
    bound = F()
    u = v
    all_steps = []
    for t, qs in stages:
        assert t < u and all(F() < q <= 1 for q in qs)
        steps = [matrix(edges, h, q) for q in qs]
        all_steps.extend(steps)
        b = u - t
        weights = [weight(b, h, q) for q in qs]
        for p, w in zip(steps, weights):
            for x in b:
                for y in b:
                    assert w[x] * p[x].get(y, 0) == w[y] * p[y].get(x, 0)
        rate = prod(1 - expansion(w, p, b)**2 / 2 for p, w in zip(steps, weights))
        alive = act(steps, b, dict.fromkeys(b, F(1)))
        gain = rate**2 * sum(weights[-1].values())
        assert sum(weights[0][x] * alive[x]**2 for x in b) <= gain
        r = sqrt_upper(gain / min(weights[0].values()))
        errors = sum(max(loss(p, x, u if x in b else t) for x in u) for p in steps)
        failed = act(steps, v, {x: F(1) for x in v - t})
        for x in u:
            assert failed[x] <= alive.get(x, 0) + errors <= r + errors
        bound += r + errors
        for a in subsets(b):
            f = act(steps, a, dict.fromkeys(a, F(1)))
            w0 = weight(a, h, qs[0])
            exit_weight = sum(w0[x] * (1 - f[x]) for x in a)
            assert exit_weight <= sum(boundary(weight(a, h, q), p, a)
                                      for q, p in zip(qs, steps))
        u = t
    terminal = act(all_steps, v, {x: F(1) for x in v - u})
    assert max(terminal.values()) <= bound
    return max(terminal.values()), bound


def cycles():
    # At inverse temperature zero the killed matrix
    # has eigenvalue -1/2 for the following signed function.
    edges = [[1, 2], [0, 2], [0, 1]]
    p = matrix(edges, [0, 1, 1], F(1))
    assert act([p], {1, 2}, {1: F(1), 2: F(-1)}) == {1: F(-1, 2), 2: F(1, 2)}
    failure, bound = schedule(edges, [0, 1, 1], [({0}, [F(1)] * 13)])
    assert failure == F(1, 2**13) and bound < F(1, 3)
    # A single edge exhibits periodicity in the full chain without any holding.
    edge = matrix([[1], [0]], [0, 1], F(1), False)
    assert act([edge, edge], {0, 1}, {0: F(1)}) == {0: F(1), 1: F()}
    assert schedule([[1], [0]], [0, 1], [({0}, [F(1)])])[0] == 0
    edges = [[(x - 1) % 4, (x + 1) % 4] for x in range(4)]
    for h in ([0, 1, 3, 2], [0, 2, 1, 2], [0, 3, 3, 3]):
        for t in ({0, 1}, {0, 2}, {0, 2, 3}):
            schedule(edges, h, [(t, [F(3, 4), F(1, 2)]), ({0}, [F(1, 3), F(1, 5)])])
    failure, bound = schedule(edges, [0, 1, 3, 2],
                              [({0, 1}, [F(1, d) for d in range(16, 48)]),
                               ({0}, [F(1, d) for d in range(64, 112)])])
    assert bound < F(1, 5)
    print(f"Cycle under strict cooling: worst failure {float(failure):.6g}, bound {float(bound):.6g}")


def cube():
    # Check all band cuts at N = 2 using temperatures from each stage.
    n, d = 2, 4
    edges = [[x ^ (1 << i) for i in range(d)] for x in range(1 << d)]
    h = [x.bit_count() if x < 4 else (5 * n if x >= 12 else 6 * n)
         for x in range(1 << d)]
    face = set(range(4))
    for b, q in ((set(range(4, 16)), F(1, 4)), (set(range(4, 16)), F(2, 11)),
                 (face - {0}, F(1, 16)), (face - {0}, F(1, 32))):
        p = matrix(edges, h, q)
        phi = expansion(weight(b, h, q), p, b)
        if 4 in b:
            assert n**4 <= q**-n <= n**5
            assert phi >= F(1, d * n**5)
            assert max(loss(p, x, face) for x in face) <= F(2, d * n**20)
        else:
            assert phi >= F(1, 2 * d)
            assert max(loss(p, x, face) for x in b) <= F(2, d * n**(20 * n))
    for n in (2, 3, 8, 17, 64, 511):
        d = n + 2
        assert F(32 * n**13, d**2 * n**10) >= 8 * n
        assert 320 * n**3 * ceil(log(n)) / (2 * d)**2 >= 20 * n * log(n)
        for i in range(1, n // 8 + 1):
            assert (n - i) * exp(-1) > 2 * i
    print("Cube cuts, leakage, stage lengths and drift pass.")


def spanning():
    # Printed threshold in Doerr, Rajabi and Witt, Algorithmica 86, p. 81.
    for n in (16, 64, 256, 1024):
        m = n * (n - 1) // 2
        ell = (m * n * log(m * n))**2
        a = log(4 * (ell - 1) * n)
        t = ceil((ell / 2) * log(a * n * n))
        temp = n**2 * exp(t * log1p(-1 / ell))
        insert = (1 - 2/n) * exp(-2 / temp)
        assert insert > 1 / n
        print(f"K_{n}: next insertion from the optimum {insert:.6g}, delta {1/n:.6g}")


if __name__ == "__main__":
    cycles()
    cube()
    spanning()
