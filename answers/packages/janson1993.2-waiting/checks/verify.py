"""Exhaustive endpoint histories and rational coefficient bounds."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import factorial, gamma, log, pi, sqrt


def classify(n, pairs, counts):
    """Return the positive excesses or None when the core is unclean."""
    adj = [[] for _ in range(n)]
    for (i, j), multiplicity in zip(pairs, counts, strict=True):
        adj[i].extend([j] * multiplicity)
        adj[j].extend([i] * multiplicity)
    # A loop occurs twice in the adjacency list.
    queue = [i for i, row in enumerate(adj) if len(row) == 1]
    while queue:
        i = queue.pop()
        if not adj[i]:
            continue
        j = adj[i].pop()
        adj[j].remove(i)
        if len(adj[j]) == 1:
            queue.append(j)
    if any(len(row) > 3 for row in adj):
        return None
    excess = []
    unseen = {i for i, row in enumerate(adj) if row}
    while unseen:
        queue = [unseen.pop()]
        surplus = 0
        while queue:
            row = adj[queue.pop()]
            surplus += len(row) - 2
            for v in row:
                if v in unseen:
                    unseen.remove(v)
                    queue.append(v)
        assert surplus % 2 == 0
        if surplus > 0:
            excess.append(surplus // 2)
    return excess


def ratio(r):
    if not r:
        return Q(1)
    e = Q(factorial(6*r), factorial(2*r)*factorial(3*r)*2**(3*r)*6**(2*r))
    k = Q(5, 36) * Q(3, 2)**r * factorial(r-1)
    return k/e


def game(n):
    pairs = list(combinations_with_replacement(range(n), 2))
    histories = {(0,) * len(pairs): (1, 1)}
    clean_mean, game_mean = Q(0), Q(0)
    capped = [Q(0)] * (n//2 - 1)
    for m in range(3*n//2 + 1):
        clean, live = defaultdict(int), defaultdict(int)
        candidates = defaultdict(lambda: [0, 0])
        for state, (all_count, alive_count) in histories.items():
            xs = classify(n, pairs, state)
            if xs is None:
                continue
            if len(xs) > 1:
                alive_count = 0
            r = sum(xs)
            clean[r] += all_count
            live[r] += alive_count
            for i, (v, w) in enumerate(pairs):
                key = state[:i] + (state[i]+1,) + state[i+1:]
                mult = 1 if v == w else 2
                candidates[key][0] += mult * all_count
                candidates[key][1] += mult * alive_count
        histories = candidates
        for r in clean:
            assert 2*r <= n
            assert live[r] == clean[r] * ratio(r)
        den = n**(2*m)
        clean_mean += Q(sum(clean.values()), den)
        game_mean += Q(sum(live.values()), den)
        for j in range(len(capped)):
            capped[j] += Q(sum(x for r, x in clean.items() if r < j+2), den)
    # The infinite tail of the threshold distribution can be grouped
    # exactly at the maximum possible clean excess.
    mixed = ratio(n//2)*clean_mean + sum(
        (ratio(j+1)-ratio(j+2))*h for j, h in enumerate(capped))
    assert mixed == game_mean
    if n <= 3:
        assert game_mean == clean_mean
    else:
        assert game_mean < clean_mean
    if n == 1:
        assert game_mean == 2
    return game_mean


def atan_bounds(x):
    powers = [(-1)**k * x**(2*k+1)/(2*k+1) for k in range(26)]
    return sum(powers), sum(powers[:-1])


def constants():
    l5, h5 = atan_bounds(Q(1, 5))
    l239, h239 = atan_bounds(Q(1, 239))
    lo_pi, hi_pi = 16*l5 - 4*h239, 16*h5 - 4*l239
    # 2 sqrt(3) log(2+sqrt(3)) from the series of artanh(1/sqrt(3)).
    lo_log = sum(Q(4, 3**i * (2*i+1)) for i in range(80))
    hi_log = lo_log + Q(6, 3**80)
    lo = Q(11, 16)*(Q(12, 5)-hi_pi+lo_log)
    hi = Q(11, 16)*(Q(12, 5)-lo_pi+hi_log)
    assert hi - lo < Q(1, 10**34)
    # Scale all gamma ratios by u_1 for exact arithmetic.
    mean = Q(14, 9)
    a, s = Q(1), Q(0)
    for j in range(4096):
        if j < 100:
            mass = ratio(j+1) - ratio(j+2)
            assert 0 < mass <= Q(5, 36*(j+1)*(j+2))
            assert mass * mean / 2 == Q(5, 154) * Q(14, 9) * a
            r = j+2
            mean *= Q((3*r-1)*(6*r+1), 9*(2*r-1)*r)
        nxt = a * Q(4*(j+1)*(3*j+5), (2*j+3)*(6*j+17))
        assert a + Q(3, 2)*(j+3)*nxt <= Q(3, 2)*(j+2)*a
        assert Q(3, 2)*(j+1)*a <= a + Q(3, 2)*(j+2)*nxt
        s, a = s+a, nxt
    lower, upper = s + Q(3, 2)*4097*a, s + Q(3, 2)*4098*a
    assert lower < lo < hi < upper
    assert upper - lower < Q(1, 10**5)
    c = 3**0.25 * gamma(0.25) / 2**3.25
    u1 = 0.75**(1/3) * gamma(4/3)
    b = 5*u1/144 * (12/5 - pi + 2*sqrt(3)*log(2 + sqrt(3)))
    assert abs(b - 5*u1/99*float(lo)) < 1e-14
    print(f"Late coefficient {5*pi*c/18:.14f}, critical coefficient {b:.14f}")


if __name__ == "__main__":
    for size in range(1, 6):
        print(f"n={size}, exact mean {game(size)}")
    constants()
