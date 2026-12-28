"""Exact labelled pairing and switching checks. Run with Python 3.11 or later."""
from itertools import combinations_with_replacement, product
from math import comb, factorial, prod
from functools import cache
from fractions import Fraction


def pairs(stubs):
    return prod(range(1, stubs, 2)) if stubs % 2 == 0 else 0


def forest(d):
    if not d:
        return 1
    slots = 2 * len(d) - sum(d)
    return max(0, slots) * factorial(len(d) - 1) * prod(d)


def by_core(d):
    result = 0
    for b in product(*[(0, *range(2, x + 1)) for x in d]):
        if sum(b) - 2 * sum(map(bool, b)) != sum(d) - 2 * len(d):
            continue
        outer = tuple(x for x, y in zip(d, b) if not y)
        result += (pairs(sum(b)) * forest(outer)
                   * prod(comb(x, y) for x, y in zip(d, b)))
    return result


def splits(d):
    # The component of the first label is distinguished.
    for mask in range(1, 1 << len(d), 2):
        yield (tuple(x for i, x in enumerate(d) if mask >> i & 1),
               tuple(x for i, x in enumerate(d) if not mask >> i & 1))


@cache
def connected(d):
    return pairs(sum(d)) - sum(connected(a) * pairs(sum(b))
                               for a, b in splits(d) if b)


@cache
def no_tree(d):
    if not d:
        return 1
    return sum(connected(a) * no_tree(b)
               for a, b in splits(d) if sum(a) >= 2 * len(a))


def check():
    for n in range(1, 8):
        for d in combinations_with_replacement(range(1, 6), n):
            if sum(d) % 2 or sum(d) > 22:
                continue
            assert by_core(d) == no_tree(d), d
            if sum(d) == 2 * n - 2:
                assert connected(d) == factorial(n - 2) * prod(d), d
            for k in range(2, n + 1):
                w = n
                r = 2 * w - sum(d)
                if r < 2 or sum(d[:k]) != 2*k - 2:
                    continue
                lhs = Fraction(connected(d[:k]) * forest(d[k:]), forest(d))
                rhs = (Fraction(1, 2 * (k - 1)) if w == k else
                       Fraction((r - 2)*w, r*k*(k-1)*(w-k)*comb(w,k)))
                assert lhs == rhs, d
    for k in range(1, 301):
        m = 3*k + 1
        s = m + 1
        ratio = Fraction(factorial(m)**2 * factorial(m-1),
                         256**s * 24 * 6**k * 2**m * factorial(k)
                         * factorial(2*k+2) * factorial(2*m))
        assert ratio * 2**(26+36*k) >= 1
        assert 4*factorial(3*k) >= factorial(k)*factorial(2*k+2)
    print("Core weights, empty forests, free trees, repair and switching bounds pass.")


if __name__ == "__main__":
    check()
