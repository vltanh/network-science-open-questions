"""Exact finite checks for hitting prescribed sets and attaining fastest coverage."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product

from verify import chains


def cycle(n):
    return ((F(1, n),) * n,
            tuple(tuple(F(int((w-v) % n in (1, n-1)), 2) for w in range(n))
                  for v in range(n)))


def distributions(pi, kernel, horizon):
    law = {(1 << v, v): mass for v, mass in enumerate(pi) if mass}
    for m in range(1, horizon + 1):
        assert sum(law.values()) == 1
        yield m, law
        nxt = defaultdict(F)
        for (seen, v), mass in law.items():
            for w, p in enumerate(kernel[v]):
                if p:
                    nxt[seen | (1 << w), w] += mass * p
        law = nxt


def test(pi, kernel, extremizer=False):
    n = len(pi)
    states = range(n)
    assert n >= 3 and all(sum(row) == 1 and min(row) >= 0 for row in kernel)
    for v, w in product(states, repeat=2):
        assert pi[v] * kernel[v][w] == pi[w] * kernel[w][v]
    score = sum(pi[v] * kernel[v][w] * 4 * kernel[w][v] * (1 - kernel[w][v])
                for v, w in product(states, repeat=2) if v != w)
    assert 0 <= score <= 1
    for m, law in distributions(pi, kernel, n+2):
        if m < 2:
            continue
        for r in range(min(m, n) + 1):
            if n > 6 and r < n:
                continue
            for subset in combinations(states, r):
                mask = sum(1 << v for v in subset)
                prob = sum(p for (seen, _), p in law.items() if seen & mask == mask)
                for x in (F(0), F(1, 7), F(1, 2), F(1)):
                    assert prob * x**(m-r) <= ((1+x)/2)**(m-2)
                if r == m == n:
                    best = F(1, 2)**(n-2)
                    assert prob**2 <= best**2 * score
                    assert (prob == best) == extremizer
                    if prob == best:
                        assert all(p == F(1, n) for p in pi)
                        assert all(kernel[v][v] == 0 for v in states)
                        assert all(p == F(1, 2) for row in kernel for p in row if p)


def main():
    if not __debug__:
        raise RuntimeError("Run without Python optimization so assertions execute.")
    for pi, kernel in chains():
        test(pi, kernel)
    test((F(1, 2), F(1, 2), 0), ((0, 1, 0), (1, 0, 0), (0, 1, 0)))
    for n in range(3, 14):
        test(*cycle(n), extremizer=True)
    for a in range(1, 10):
        p = F(a, 10)
        test((F(1, 4),) * 4, ((0, p, 0, 1-p), (p, 0, 1-p, 0),
                              (0, 1-p, 0, p), (1-p, 0, p, 0)), extremizer=(2*p == 1))
    print("Exact target probabilities, stability and cycle checks passed.")


if __name__ == "__main__":
    main()
