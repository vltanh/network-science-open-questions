"""Exact checks for the coefficients of the selective trace. Python 3.10+."""

from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import comb


def direct(n, k):
    """Degree four. A window of length two fails exactly on distinct loops."""
    count = total = 0
    for gens in product(permutations(range(n)), repeat=2):
        total += 1
        perm = [p for g in gens for p in (g, tuple(g.index(v) for v in range(n)))]
        for root in range(n):
            paths = Counter({(root, -2, False): 1})
            for _ in range(k):
                step = Counter()
                for (v, prev, loop), ways in paths.items():
                    for a, action in enumerate(perm):
                        w = action[v]
                        if a == prev ^ 1:
                            continue
                        if loop and w == v and a // 2 != prev // 2:
                            continue
                        step[w, a, w == v] += ways
                paths = step
            count += sum(num for (v, _, _), num in paths.items() if v == root)
    return F(count, total)


def patterns(g, k):
    """Explore partial bijections in order of first visits. Use a two-step test."""
    out = Counter()
    prescribed = {}

    def walk(vertices, v, prev, loop, remaining):
        if not remaining:
            if v == 0:
                sizes = tuple(sum(a == 2 * j for (_, a) in prescribed) for j in range(g))
                out[vertices, sizes] += 1
            return
        for a in range(2 * g):
            if a == prev ^ 1:
                continue
            key = (v, a)
            fixed = key in prescribed
            targets = [prescribed[key]] if fixed else range(vertices + 1)
            for w in targets:
                if loop and w == v and a // 2 != prev // 2:
                    continue
                inverse = (w, a ^ 1)
                if not fixed and inverse in prescribed:
                    continue
                if not fixed:
                    prescribed[key] = w
                    prescribed[inverse] = v
                walk(max(vertices, w + 1), w, a, w == v, remaining - 1)
                if not fixed:
                    del prescribed[key], prescribed[inverse]

    walk(1, 0, -2, False, k)
    return out


def falling(n, r):
    ans = 1
    for j in range(r):
        ans *= n - j
    return ans


def expectation(table, n):
    answer = F()
    for (v, sizes), mult in table.items():
        if v <= n:
            term = F(mult * falling(n, v))
            for e in sizes:
                term /= falling(n, e)
            answer += term
    return answer


def coefficient(table, order):
    result = 0
    for (v, sizes), mult in table.items():
        j = order - sum(sizes) + v
        if j < 0:
            continue
        terms = [mult] + [0] * j
        for i in range(v):
            for h in range(j, 0, -1):
                terms[h] -= i * terms[h - 1]
        for e in sizes:
            for i in range(e):
                for h in range(1, j + 1):
                    terms[h] += i * terms[h - 1]
        result += terms[j]
    return result


def check_exposure():
    for k in range(1, 6):
        table = patterns(2, k)
        for n in range(1, 5):
            assert direct(n, k) == expectation(table, n), (n, k)
    for g in (2, 3, 5):
        d = 2 * g
        table = patterns(g, 2)
        assert [coefficient(table, i) for i in range(5)] == [d**2, -d*(d-2), 0, 0, 0]
    print("Exposure agrees with exact permutation averages and the length-two coefficients.")


def cycle_walks(length, bridge, root, limit):
    """Degree ten. Cover the outer cycle, requiring some cycle edge to be used exactly once."""
    adj = [[] for _ in range(length + bridge)]

    def edge(x, y, tag):
        adj[x].append((y, tag))
        adj[y].append((x, -tag))

    edge(0, 0, 1)
    edge(0, 0, 2)
    for i in range(bridge):
        edge(i, i+1, 3+i)
    base = 3 + bridge
    for j in range(length):
        edge(bridge+j, bridge+(j+1) % length, base+j)

    paths = Counter({(root, 0, 0, 0, False): 1})
    totals = [0]
    for _ in range(limit):
        step = Counter()
        for (v, prev, used, repeated, bad), num in paths.items():
            for w, tag in adj[v]:
                if prev == -tag:
                    continue
                bit = (1 << (abs(tag)-base)) if abs(tag) >= base else 0
                twice = repeated | (used & bit)
                if twice == (1 << length) - 1:
                    continue
                fail = 0 < abs(prev) <= 2 and abs(tag) <= 2 and abs(prev) != abs(tag)
                step[w, tag, used | bit, twice, bad or fail] += num
        paths = step
        totals.append(sum(num for (v, _, used, _, bad), num in paths.items()
                          if bad and v == root and used == (1 << length) - 1))
    return totals, len(adj[root])


def check_shapes():
    limit = 34
    single = [0] + [4 * (3**(j-1) - 1) for j in range(1, limit+1)]
    double = [sum(16 * (3**(j-2) - 1) for _ in range(1, j)) for j in range(limit+1)]
    for length in (4, 7):
        for ell in range(5):
            for root in range(ell + length):
                actual, deg = cycle_walks(length, ell, root, limit)
                assert deg == (6 if ell == root == 0 else 5 if root == 0
                               else 3 if root == ell else 2)
                expected = []
                for k in range(limit+1):
                    b = k - length - 2 * ell
                    m = b - 2 * root
                    one = single[b] if b >= 0 else 0
                    two = double[m] if m >= 0 else 0
                    if root > ell:
                        count = one
                        for distance in (root - ell, length - root + ell):
                            remaining = b - 2*distance
                            if remaining >= 0:
                                count += single[remaining]
                            if remaining >= 2*ell:
                                count += double[remaining - 2*ell]
                    else:
                        count = 2*one + two
                    expected.append(2*count)
                assert actual == expected, (length, ell, root, actual, expected)
    print("Direct walk counts agree at each root position on the degree-ten cores.")


def check_principal():
    q, d, D = 9, 10, 6
    z = F(1, q)
    B = 4*z/(1-3*z) - 4*z/(1-z)
    dB = 4*z/(1-3*z)**2 - 4*z/(1-z)**2
    B2 = (4*z/(1-3*z))**2 - (4*z/(1-z))**2
    T = z**2/(1-q*z**2)
    dT = 2*z**2/(1-q*z**2)**2
    J = z**4/(1-q*z**4)

    def tail(degree):
        return 1 + (d-degree)*T

    K = comb(5, 2)*F(D, q*d)
    U = K*tail(2)*B*(D-1+q*(q-1)*T)
    slope = comb(5, 2)*D**2 * B / q**2
    assert U == slope == F(20, 27)
    deriv = U*((d-2)*dT/tail(2) + dB/B + q*(q-1)*dT/(D-1+q*(q-1)*T))
    V = K*((D-1)*tail(6)*(2*B+B2) + q*(q-1) * (
        tail(3)*(2*B*T+B2*J) + tail(5)*(2*B+B2)*T + tail(2)*(2*B*q*T**2+B2*q*T*J)))
    V += K*2*tail(2)/(q**2-1)*((D-1)*(B+B2) + q*(q-1)*(B*T+B2*J))
    C = U + deriv - V
    assert C == F(7, 12)
    print(f"For d = 10 the principal polynomial at order two is {C} minus {slope} k.")

    # Test the Taylor certificate with this principal polynomial plus a subcritical term.
    def seq(k):
        return C - U*k + F(1, 3)**k if k >= 0 else 0

    a = [seq(k)-2*seq(k-1)+seq(k-2) for k in range(81)]
    b, eta = F(4, 3), F(1, 2)
    M = U + 2*(C+U) + 27
    for h, target in enumerate((-U, -C-U)):
        for n in (0, 1, 7, 41, 81):
            err = abs(target - sum(a[j]*comb(j, h) for j in range(n)))
            assert err * b**n * eta**h <= M
    print("Rational Taylor truncations lie within the certificate.")


if __name__ == "__main__":
    check_exposure()
    check_shapes()
    check_principal()
