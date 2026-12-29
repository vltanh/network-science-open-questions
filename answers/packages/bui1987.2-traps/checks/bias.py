"""Independent finite tests for the switching, pass and entropy calculations."""
from itertools import combinations, product
from math import erfc, exp, fsum, lgamma, log, pi, sqrt


def cost(edges, side):
    return sum((x in side) != (y in side) for x, y in edges)


def optimum(edges, n):
    return min((cost(edges, set(side)), side)
               for side in combinations(range(n), n // 2) if side[0] == 0)


def gains(edges, side, n, d):
    adj = [set() for _ in range(n)]
    for x, y in edges:
        assert x < y
        adj[x].add(y)
        adj[y].add(x)
    assert all(len(neighbors) == d for neighbors in adj)
    return [sum(1 if (x in side) != (y in side) else -1 for y in adj[x])
            for x in range(n)]


def switching(d):
    # Two cliques with deleted edges and a regular completion.
    m = d + 1
    n, r = 2 * m, m // 2
    left = set(range(m))
    right = set(range(m, n))
    inside = set(combinations(left, 2)) - {(0, i) for i in range(1, r+1)} - {(1, r)}
    edges = inside | {(m+x, m+y) for x, y in inside}
    edges |= {(0, m), (r, m+1), (1, m+r), (r, m+r)}
    edges |= {(0, m+i) for i in range(1, r)} | {(i, m) for i in range(1, r)}
    before = gains(edges, left, n, d)
    assert {x for x, g in enumerate(before) if g >= 1} == {0, m}
    assert before[0] == before[m] == 1
    assert optimum(edges, n) == (d+3, tuple(range(m)))
    edges -= {(0, m+1), (r, m+r)}
    edges |= {(0, r), (m+1, m+r)}
    assert optimum(edges, n) == (d+1, tuple(range(m)))
    after = gains(edges, left, n, d)
    assert all(x >= y for x, y in zip(before, after))
    assert max(after[x] for x in left) == -1
    assert max(after[x] for x in right) == after[m] == 1
    # Duplicate and stitch across equally labelled vertices.
    both = edges | {(x+n, y+n) for x, y in edges}
    side = left | {x+n for x in left}
    other = set(range(2*n)) - side
    for b in [0, 2]:
        if b:
            x, y = min(e for e in edges if set(e) <= right)
            both -= {(x, y), (n+x, n+y)}
            both |= {(x, n+x), (y, n+y)}
        assert cost(both, set(range(n))) == b
        # For b = 2, each former half remains connected after deleting xy.
        # A distinct bisection must cut within both former halves.
        for base in [0, n]:
            reached = {base}
            for _ in range(n):
                for e in both:
                    if reached.intersection(e) and all(base <= v < base+n for v in e):
                        reached.update(e)
            assert len(reached) == n
        current = cost(both, side)
        assert current == 2*(d+1) and current > b
        g = gains(both, side, 2*n, d)
        assert g == after + after
        for x, y in product(side, other):
            delta = current - cost(both, side ^ {x, y})
            assert delta == g[x] + g[y] - 2*(tuple(sorted((x, y))) in both)
            assert delta <= 0
        # Prescribe an exchange pass. Compare the gain drift on unmarked
        # unlocked vertices to recomputation at every step.
        original = side.copy()
        moving = side.copy()
        unlocked = set(range(2*n))
        marked = {v for e in both if e[0] < n <= e[1] for v in e}
        for a, c in zip(sorted(original), sorted(other, reverse=True)):
            now = gains(both, moving, 2*n, d)
            for half in (set(range(n)), set(range(n, 2*n))):
                wrong = (original ^ set(range(n))) & half
                changes = (original ^ moving) & half
                for v in (half & unlocked) - marked:
                    adj = {w for e in both if v in e for w in e if w != v}
                    moved = adj & changes
                    drift = len(moved & wrong) - len(moved - wrong)
                    assert now[v] == g[v] + (2 if v in wrong else -2)*drift
            moving ^= {a, c}
            unlocked -= {a, c}
    print(f"switch, stitch, swap and pass checks passed at d={d}")


def counts():
    for k in range(41):
        for z in range(k//10+1):
            # Use the smallest admissible good set, largest bad set,
            # and maximum number of exceptions.
            good = (k+10*z)//2+1
            bad = (k-10*z-1)//2
            for p in range(k+1):
                if bad >= 0 and (good-p <= z or k <= p+bad+z):
                    assert k+2*z < 2*p
    for d in range(1, 51):
        for g in range(-d, d+1, 2):
            for a in range(2*d+3):
                new = abs(a-1)
                delta = -5*g + 2*(new**2 - a**2)
                if g > 0 or a >= 2*d:
                    assert delta < 0
    print("surplus and energy tests passed")


def normal_cdf(t):
    return 0.5*erfc(-t/sqrt(2))


def tilted(t, d):
    # Evaluate F_d on the truncated exponential tilt of parameter t.
    def entries():
        for j in range((d+1)//2):
            x = (d-2*j)/sqrt(d)
            mass = exp(lgamma(d+1)-lgamma(j+1)-lgamma(d-j+1)-d*log(2)+t*x)
            yield x, mass
    norm = fsum(w for _, w in entries())
    z = fsum(x*w for x, w in entries())/norm
    p = (1-z/sqrt(d))/2
    h = -p*log(p) - (1-p)*log(1-p)
    return log(2)-t*z+log(norm) + d*(log(2)-h)/2


def limit():
    lo, hi = 0.0, 1.0
    for _ in range(60):
        t = (lo+hi)/2
        if t*normal_cdf(t) < exp(-t*t/2)/sqrt(2*pi):
            lo = t
        else:
            hi = t
    t = (lo+hi)/2
    rate = log(2*normal_cdf(t)) - t*t/2
    assert 0.19922 < rate < 0.19924
    print(f"normal stationary point {t:.8f}, limiting rate {rate:.8f}")
    for d in [100000, 100001]:
        value = tilted(t, d)
        print(f"finite tilt at d={d} gives {value:.8f}")
        assert abs(value-rate) < 0.002


if __name__ == "__main__":
    for degree in [5, 7, 9]:
        switching(degree)
    counts()
    limit()
