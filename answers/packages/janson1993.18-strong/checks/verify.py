"""Exact checks of slot counts and leading strong component coefficients."""
from fractions import Fraction as Q
from itertools import permutations
from math import comb, factorial as fact, prod


def exhaustive(a, b):
    """Enumerate injections, testing reachability directly."""
    n = a + b
    heads = [*range(n), *range(a, n)]
    tails = [*range(n), *range(a)]
    signed = strong = 0
    for assignment in permutations(range(len(tails)), len(heads)):
        reach = [1 << i for i in range(n)]
        for t, h in zip(assignment, heads):
            reach[tails[t]] |= 1 << h
        for k in range(n):
            for i in range(n):
                if reach[i] & (1 << k):
                    reach[i] |= reach[k]
        if n and all(r == (1 << n) - 1 for r in reach):
            strong += 1
        if all(reach[h] & (1 << tails[t]) for t, h in zip(assignment, heads)):
            signed += (-1) ** len(set(reach))
    return signed, strong


def integer_tables(n):
    """Compute both integer tables in increasing total order."""
    signed, strong = {(0, 0): 1}, {(0, 0): 0}
    for total in range(1, 2*n + 1):
        for a in range(max(0, total-n), min(n, total) + 1):
            b = total - a
            s = t = 0
            for u in range(a + 1):
                for v in range(b + 1):
                    if (u, v) == (a, b):
                        continue
                    ways = comb(a, u) * comb(b, v)
                    available = max(0, 2*a + b - u - 2*v)
                    needed = a + 2*b - u - 2*v
                    extensions = comb(available, needed) * fact(needed)
                    s -= ways * signed[u, v] * extensions
                    if u + v:
                        t += ways * (u + v) * strong[u, v] * signed[a-u, b-v]
            assert t % total == 0
            signed[a, b], strong[a, b] = s, -s - t // total
            assert strong[a, b] >= 0
            if a < b:
                assert s == strong[a, b] == 0
            else:
                x = a - b
                rising = prod(3*b - 1 + i for i in range(x))
                assert s == comb(a, x) * 2**x * rising * signed[b, b]
    return signed, strong


def accelerated(n):
    """Stream the auxiliary rows to evaluate equations (1) and (2)."""
    f = [Q(1)] + [Q(0)] * n
    pref = [Q(1)]
    coeff = [1]
    for j in range(1, n+1):
        pref.append(pref[-1] * (2*j - 1) / 2)
        p, rem = divmod(coeff[-1] * (3*j) * (3*j-1) * (3*j-2), j * (2*j) * (2*j-1))
        assert not rem
        coeff.append(p)
    middle = [1] + [x // 3 for x in coeff[1:]]
    left = [1] + [(j-3)*middle[j] // (3*j-1) for j in range(1, n+1)]
    for j in range(1, n+1):
        f[j] -= pref[j] * middle[j]
    for m in range(1, 3*n - 1):
        row = [1]
        for j in range(1, n+1):
            row.append(8*row[-1] - coeff[j] + middle[j] + left[j])
        left, middle, coeff = middle, coeff, row
        if (m+1) % 3 == 0:
            b = (m+1) // 3
            for j in range(1, n-b+1):
                f[b+j] -= f[b] * pref[j] * row[j]
    s = [Q(0)]
    for r in range(1, n+1):
        s.append(-f[r] - sum(k * s[k] * f[r-k] for k in range(1, r)) * Q(1, r))
    return f, s


def published(n):
    """Evaluate the bivariate formula of Dovgal et al., Remark 3.13."""
    # Arrays use ordinary coefficients of z^i w^j through z^(2n) w^(3n).
    d = 3*n
    zero = [Q(0)] * (d+1)
    unit = [Q(1), *zero[1:]]

    def add_product(out, x, y, scale):
        for i, xi in enumerate(x):
            if xi:
                for j, yj in enumerate(y[:d+1-i]):
                    if yj:
                        out[i+j] += scale * xi * yj

    m = [unit]
    reciprocal = [unit]
    hadamard = [unit]
    negative_log = [zero]
    for i in range(1, 2*n+1):
        m.append([Q(i**(2*j), 2**j * fact(j) * fact(i)) for j in range(d+1)])
        inv = zero.copy()
        for k in range(1, i+1):
            add_product(inv, m[k], reciprocal[i-k], -1)
        reciprocal.append(inv)
        h = zero.copy()
        add_product(h, m[i], inv, fact(i))
        hadamard.append(h)
        # H times the derivative of -log H equals -H'.
        ell = [-x for x in h]
        for k in range(1, i):
            add_product(ell, negative_log[k], hadamard[i-k], Q(-k, i))
        negative_log.append(ell)
    return [Q(0)] + [
        sum((-1)**k * comb(3*r-1, k) * negative_log[2*r-k][3*r-k]
            for k in range(2*r+1))
        for r in range(1, n+1)
    ]


def main():
    signed, strong = integer_tables(14)
    for a in range(4):
        for b in range(4):
            assert exhaustive(a, b) == (signed[a, b], strong[a, b])
    f, s = accelerated(60)
    for r in range(15):
        scale = 4**r * fact(r)**2
        assert scale * f[r] == signed[r, r]
        assert scale * s[r] == strong[r, r]
    assert s[1:6] == [Q(1, 2), Q(17, 8), Q(275, 12), Q(26141, 64), Q(1630711, 160)]
    assert s[:9] == published(8)
    for r in range(1, len(s)):
        k = 4**r * fact(r)**2 * s[r]
        assert k.denominator == 1 and 0 < k <= fact(3*r)
    for r in range(1, 7):
        print(r, strong[r, r], f[r], s[r])


if __name__ == "__main__":
    main()
