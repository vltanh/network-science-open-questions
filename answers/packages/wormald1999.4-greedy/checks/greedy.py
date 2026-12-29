"""Exact drift identities, small graph runs and a numerical reflection check."""

from fractions import Fraction as F
from itertools import combinations
from random import Random
from math import exp, log


def drift(x, k):
    """Check one control, including a flat clock step at k = 0."""
    d = len(x) - 1
    u = [i * a for i, a in enumerate(x)] + [0]
    mass = sum(u)
    assert mass > 0
    r = F(sum((j - 1) * y for j, y in enumerate(u)), mass)
    dx = [
        -(j == k) + F(k, mass) * (r * (u[j + 1] - u[j]) - u[j])
        for j in range(d + 1)
    ]
    assert sum(dx) == -(1 + k)
    assert sum(j * a for j, a in enumerate(dx)) == -2 * k * (1 + r)
    for z in (F(-1, 2), F(0), F(1, 3), F(1), F(7, 5)):
        dz = F(k, mass) * ((1 + r) * z - r)
        value = sum(a * z**j for j, a in enumerate(dx))
        slope = sum(u[j] * z**(j - 1) for j in range(1, d + 1))
        assert value + slope * dz == -(z**k)
    if k:
        for i in range(1, d + 1):
            direct = sum(j * dx[j] for j in range(i + 1)) / k
            y = sum(u[:i + 1])
            out = sum(j * u[j] for j in range(i + 1))
            reflected = (r * (i * u[i + 1] - y) - out) / mass
            assert direct == reflected - 1 + int(k > i)


def pivot_run(graph, reverse, delay):
    alive = set(range(len(graph)))
    independent = set()
    effort = 0
    positive = []
    while alive:
        degree = {i: len(graph[i] & alive) for i in alive}
        active = [v for v in alive if degree[v] > 0] if delay else []
        sign = -1 if reverse else 1
        v = min(active or alive, key=lambda i: (sign * degree[i], i))
        if degree[v]:
            positive.append(v)
        assert not graph[v] & independent
        independent.add(v)
        effort += degree[v]
        alive.difference_update(graph[v])
        alive.remove(v)
    assert all(graph[v] & independent or v in independent for v in range(len(graph)))
    assert len(independent) + effort == len(graph)
    return positive, independent


def graphs(n):
    edges = list(combinations(range(n), 2))
    for mask in range(1 << len(edges)):
        g = [set() for _ in range(n)]
        for i, (u, v) in enumerate(edges):
            if mask >> i & 1:
                g[u].add(v)
                g[v].add(u)
        for reverse in (False, True):
            assert pivot_run(g, reverse, True) == pivot_run(g, reverse, False)


def projected_density(d, steps):
    """Project the Euler step for Y_i/M using log(d²/M) as time."""
    z = [0.0] * d + [1.0]
    effort = 0.0
    h = 1 / steps
    for l in range(25 * steps):
        r = d - sum(z)
        prefix = 0.0
        f = 0.5 / (1 + r)
        nxt = [0.0]
        for i in range(1, d):
            t = z[i]
            drift = r * (i * (z[i + 1] - t) - t) - i * t + prefix
            val = max(0.0, t + h * (t + f * (drift - 1)))
            assert nxt[-1] - 1e-11 <= val <= 1 + 1e-11
            nxt.append(val)
            prefix += t
        z = nxt + [1.0]
        # Trapezoidal integration of the effort per unit logarithmic mass.
        effort += h * f * d**2 * exp(-l * h) * (0.5 if l == 0 else 1)
    return 1 - effort / d


def check():
    rng = Random(199904)
    for n in range(1, 6):
        graphs(n)
    for d in range(1, 13):
        x = [rng.randrange(10) for _ in range(d)] + [1]
        for k in range(d + 1):
            drift(x, k)
            drift([0] * d + [1], k)
    benchmarks = {1: 0.5, 2: 0.5, 3: 6 * log(1.5) - 2, 4: 0.3901, 5: 0.3566}
    for d in (*benchmarks, 8, 16, 36):
        low = projected_density(d, 1024)
        high = projected_density(d, 2048)
        assert abs(high - low) < 0.00005
        if d in benchmarks:
            assert abs(high - benchmarks[d]) < 0.00005
        print(f"d={d:2d}   discrete estimates {low:.8f}   {high:.8f}")
    print("Drift, pivot and numerical checks passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    check()
