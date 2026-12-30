"""Compare both algorithms to direct counting and a literal power sum expansion."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, factorial, prod
from pathlib import Path
import subprocess
import sys

import bounded
import powers


def partitions(n, high=None):
    if n == 0:
        yield ()
        return
    for k in range(min(n, high or n), 0, -1):
        for rest in partitions(n-k, k):
            yield (k,)+rest


def z(lam):
    return prod(k**t*factorial(t) for k, t in Counter(lam).items())


@cache
def expansion(r):
    out = {(): Fraction(1)}
    for d in r:
        fresh = defaultdict(Fraction)
        for lam in partitions(d):
            for mu, value in out.items():
                fresh[tuple(sorted(lam+mu))] += value/z(lam)
        out = fresh
    return out


def literal(r, c):
    q = expansion(c)
    return sum((v*q.get(lam, 0)*z(lam) for lam, v in expansion(r).items()), Fraction())


@cache
def direct(r, c):
    if not r:
        return int(not sum(c))
    ways = 0
    for row in product(*(range(min(r[0], x)+1) for x in c)):
        if sum(row) == r[0]:
            ways += direct(r[1:], tuple(x-y for x, y in zip(c, row)))
    return ways


def record(r, c):
    return " ".join(map(str, (len(r), len(c), *r, *c))) + "\n"


def sweep(exe, cases):
    text = "".join(record(r,c) for r,c in cases)
    for opts in [[], ["--as-given"]]:
        res = subprocess.run([str(exe), *opts], input=text, text=True,
                             check=True, capture_output=True)
        answers = list(map(int, res.stdout.splitlines()))
        assert answers == list(cases.values())


def binomial_line(a, h, b):
    return sum(comb(a, b-k)*comb(h, k)*3**k for k in range(min(h,b)+1))


def main(exe):
    cases = {}
    for n in range(9):
        for r, c in product(partitions(n), repeat=2):
            want = direct(r, c)
            assert literal(r, c) == want
            assert bounded.count(r,c) == want
            if max(r+c, default=0) <= 3:
                assert powers.count(r, c) == want
            cases[(r, c)] = want
    for r, c in [((0,), (0,0)), ((2,), (1,0,2)), ((), (2,)), ((1,0,2), (0,1,2,0)),
                 ((1,2,3,1,3,1), (3,0,2,2,2,2)), ((2,2), (1,3))]:
        want = direct(r, c)
        assert powers.count(r, c) == want == literal(r, c)
        cases[(r,c)] = want
    for r,c in [((1,4,4,5), (2,2,2,3,5)), ((4,)*4, (4,)*4), ((4,6,6), (4,2,3,7))]:
        cases[(r,c)] = bounded.count(r,c)
        assert cases[(r,c)] == literal(r,c)
    assert powers.count((3,)*15, (3,)*15) == 3937477620391471128913917360384000
    sweep(exe, cases)
    for a, h in product(range(13), repeat=2):
        assert list(powers.line(a,h,a+h+2)) == [binomial_line(a,h,b) for b in range(a+h+3)]
    assert powers.count((1,)*500, (1,)*500) == factorial(500)
    assert powers.count((1,)*600, (2,)*300) == factorial(600)//2**300
    assert powers.count((2,)*300, (3,)*200) == powers.count((3,)*200, (2,)*300)
    assert powers.count((1,2,3)*300, (3,)*600) % 1000000007 == 208462375
    print("Direct enumeration, literal Hall products, signed sweeps and streamed coefficients agree.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main(Path(sys.argv[1]).resolve())
