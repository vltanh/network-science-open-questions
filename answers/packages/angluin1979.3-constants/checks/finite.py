"""Exact checks of survival bounds, star bias and terminal sampling."""

from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from pathlib import Path
import csv


def chains():
    for matching in [False, True]:
        rate = lambda j: 2*j-1 if matching else j
        for denominator in [11, 16, F(39, 2)]:
            n = max(i for i in range(1, 21) if rate(i) <= denominator)
            weight = [F(0), F(1)]
            for j in range(2, n+1):
                weight.append(weight[-1] * F(rate(j), rate(j)-1))
                if matching:
                    assert j <= weight[j]**2 <= rate(j)
                else:
                    assert weight[j] == j
            for direction in [-1, 0, 1]:
                # At positive direction all hazards dominate the reference.
                S = [F(0)] + [F(1)]*n
                for t in range(61):
                    for j, s in enumerate(S):
                        u = weight[j] * (1-F(1, denominator))**t
                        if direction >= 0:
                            assert s <= u
                        if direction <= 0:
                            assert s >= u/(1+u)
                    step = S.copy()
                    for j in range(1, n+1):
                        p = F(rate(j), denominator)
                        beta = F((j+t) % 5, 7)
                        if direction == 1:
                            p += beta * (1-p)
                        elif direction == -1:
                            p *= 1-beta
                        step[j] = p*S[j-1] + (1-p)*S[j]
                    S = step


def sampling():
    for n in range(1, 7):
        for f in product([F(0), F(1, 3), F(1)], repeat=n):
            v = f.index(max(f))
            for k in range(n+1):
                terms = {s: prod((f[i] for i in s), start=F(1))
                         for s in combinations(range(n), k)}
                total = sum(terms.values())
                assert total / len(terms) <= (sum(f) / n)**k
                assert k*total <= n*sum(w for s, w in terms.items() if v in s)


def data():
    with Path(__file__).with_name("trials.csv").open() as stream:
        rows = list(csv.DictReader(stream))
    groups = {}
    for r in rows:
        n = int(r["n"])
        alg = r["search"]
        cap = n*(n-1) // (1 if alg.startswith("DHC") else 2)
        assert 0 < int(r["edges"]) <= cap
        assert (int(r["c"]) == -1) == (int(r["edges"]) == cap)
        ok, dry, left = [int(r[key]) for key in ("success", "exhausted", "unfinished")]
        assert min(ok, dry, left) >= 0 and ok+dry+left == int(r["runs"])
        groups.setdefault((n, alg, int(r["c"])), []).append((F(r["M"]), ok, dry))
    for (n, alg, c), points in groups.items():
        b = F(1, 2) if alg == "PM" else F(1)
        assert [m for m, _, _ in points] == [b, b+F(1, 4), b+F(1, 2)]
        assert all(a <= x and d <= y for (_, a, d), (_, x, y)
                   in zip(points, points[1:]))
    assert set(groups) == set(product([256, 1024],
        ["PM", "UHC-cycle", "UHC-path", "DHC-cycle", "DHC-path"], [1, 2, 4, 8, 16, -1]))


if __name__ == "__main__":
    chains()
    sampling()
    data()
    print("Exact chain and sampling checks and trial-data invariants passed.")
