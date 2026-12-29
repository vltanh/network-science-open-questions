"""Compute component constants and compare them to finite enumeration."""

from fractions import Fraction as F
from functools import cache
from itertools import permutations, product
from math import comb, factorial
import argparse


@cache
def connected(d, s):
    return F(1) - sum(F(comb(s-1, t-1), comb(s, t)**d)*connected(d, t)
                      for t in range(1, s))


def bipartite(d, s):
    if s % 2:
        return F(0)
    return connected(2*d-1, s//2)/(2*comb(s, s//2)**(d-1))


def full(d, i, parity):
    """Large-k limit of the normalized coefficient along one parity."""
    result = F(int(i == 0))
    for s in range(1, i//(d-1)+1):
        j = i-s*(d-1)
        coeff = [factorial(s)**(d-1)] + [0]*j
        for u in range(1, s):
            for _ in range(d-1):
                for a in range(1, j+1):
                    coeff[a] += u*coeff[a-1]
        result += coeff[j]*(connected(d, s) + (-1)**parity*bipartite(d, s))
    return result


def classify(perms):
    """Test connectivity and bipartiteness by colouring the orbit of zero."""
    colours = {0: 0}
    queue = [0]
    good = True
    while queue:
        x = queue.pop()
        for p in perms:
            y = p[x]
            if y not in colours:
                colours[y] = 1-colours[x]
                queue.append(y)
            if colours[x] == colours[y]:
                good = False
    return len(colours) == len(perms[0]), good


def check_components(d, s):
    a = b = 0
    for ps in product(permutations(range(s)), repeat=d):
        conn, bip = classify(ps)
        a += conn
        b += conn and bip
    assert F(a, factorial(s)**d) == connected(d, s)
    assert F(b, factorial(s)**d) == bipartite(d, s)


def words(d, k, last=0):
    if not k:
        yield ()
        return
    for j in range(-d, d+1):
        if j and j != -last:
            for tail in words(d, k-1, j):
                yield (j,)+tail


def fixed(d, n, k):
    """Normalized trace summed over reduced words, by permutation enumeration."""
    count = 0
    word_list = list(words(d, k))
    for ps in product(permutations(range(n)), repeat=d):
        shifts = {j+1: p for j, p in enumerate(ps)}
        shifts.update({-j-1: tuple(p.index(x) for x in range(n)) for j, p in enumerate(ps)})
        for w in word_list:
            x = 0
            for j in w:
                x = shifts[j][x]
            count += x == 0
    return F(count*n, factorial(n)**d*len(word_list))


def exposed(w, n):
    """Return expected fixed points and rank-one trajectory counts."""
    values = {}
    total = F(0)
    singles = repeated = 0

    def step(x, size, pos, prob, multiplicities):
        nonlocal total, singles, repeated
        if pos == len(w):
            if x == 0:
                total += n*prob
                if len(multiplicities) == size:
                    if min(multiplicities.values()) == 1:
                        singles += 1
                    else:
                        repeated += 1
            return
        j = w[pos]
        if (x, j) in values:
            y = values[x, j]
            key = (x, j) if j > 0 else (y, -j)
            multiplicities[key] += 1
            step(y, size, pos+1, prob, multiplicities)
            multiplicities[key] -= 1
            return
        denom = n - sum(1 for _, a in values if a == j)
        for y in range(size+int(size < n)):
            if (y, -j) in values:
                continue
            values[x, j] = y
            values[y, -j] = x
            weight = (n-size if y == size else 1)/F(denom)
            key = (x, j) if j > 0 else (y, -j)
            step(y, max(size, y+1), pos+1, prob*weight, {**multiplicities, key: 1})
            del values[x, j], values[y, -j]

    step(0, 1, 0, F(1), {})
    return total, singles, repeated


def check_words(d, n, k):
    assert k <= n
    q = 2*d-1
    all_walks = [exposed(w, n) for w in words(d, k)]
    assert sum(v[0] for v in all_walks)/len(all_walks) == fixed(d, n, k)
    assert len(all_walks) == 2*d*q**(k-1)
    single = repeated = 0
    for tail in range((k-1)//2+1):
        t = 1 if tail == 0 else (q-1)*q**(tail-1)
        length = k-2*tail
        for ell in range(1, length+1):
            if length % ell == 0:
                amount = t*(q**ell+d+(d-1)*(-1)**ell)
                if ell == length:
                    single += amount
                else:
                    repeated += amount
    assert sum(v[1] for v in all_walks) == single
    assert sum(v[2] for v in all_walks) == repeated


def verify():
    for d, s in [(2, 5), (3, 4), (4, 3)]:
        for t in range(1, s+1):
            check_components(d, t)
        for k in range(1, min(4, s)+1):
            check_words(d, min(4, s), k)
    for d in range(2, 12):
        for parity in [0, 1]:
            assert full(d, 0, parity) == 1
            assert all(full(d, i, parity) == 0 for i in range(1, d-1))
            assert full(d, d-1, parity) == 1
            assert full(d, 2*(d-1), parity) == 2**(d-1)-parity
    print("Word traces, single-edge counts, component recurrences and parity checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--degree", type=int, default=4)
    parser.add_argument("--order", type=int, default=5)
    args = parser.parse_args()
    if args.degree < 4 or args.degree % 2 or args.order < 0:
        parser.error("Use an even degree at least four and nonnegative order.")
    verify()
    d = args.degree//2
    print("i   f_i   A_i(even limit)   A_i(odd limit)")
    for i in range(args.order+1):
        print(i, int(i == 0), full(d, i, 0), full(d, i, 1), sep="   ")
