"""Exact path checks for the range comparison. Run with Python 3.11 or later."""

from fractions import Fraction as F
from itertools import product
from math import prod

ONE = F(1)
BETA, TILT, ETA = F(1, 2), F(3, 2), F(1, 4)


def multiply(a, b):
    return tuple(tuple(sum(x * y for x, y in zip(row, col, strict=True))
                       for col in zip(*b, strict=True)) for row in a)


def windows(mask, delay, span):
    for t in range(1, len(mask) + 1):
        s = next((j for j in range(max(1, t - span), t - delay + 1)
                  if mask[j - 1]), None)
        yield (max(0, t - delay), False) if s is None else (s, True)


def patterns():
    for mask in product((False, True), repeat=11):
        for delay in (1, 2, 3, 4):
            for ratio in (1, 2, 3):
                span = delay * ratio
                previous = missed = 0
                for t, (s, found) in enumerate(windows(mask, delay, span), 1):
                    assert previous <= s < t and s >= t - span
                    if found:
                        assert mask[s - 1] and delay <= t - s <= span
                    else:
                        missed += mask[t - 1]
                    assert missed * ratio <= delay * ratio + t
                    previous = s


def chains():
    # Every symmetric stochastic matrix on three states with entries in thirds.
    for a, b, c in product(range(4), repeat=3):
        if max(a + b, b + c, c + a) > 3:
            continue
        rows = ((3-a-b, a, b), (a, 3-a-c, c), (b, c, 3-b-c))
        yield (F(1, 3),) * 3, tuple(tuple(F(x, 3) for x in row) for row in rows)
    # Period two and nonuniform stationary mass.
    yield (F(1, 4), F(1, 2), F(1, 4)), (
        (0, ONE, 0), (F(1, 2), 0, F(1, 2)), (0, ONE, 0))
    # Reflected biased walk.
    yield (F(1, 13), F(3, 13), F(9, 13)), (
        (F(1, 4), F(3, 4), 0), (F(1, 4), 0, F(3, 4)), (0, F(1, 4), F(3, 4)))


def probability(pi, kernel, path):
    return pi[path[0]] * prod(kernel[i][j] for i, j in zip(path, path[1:]))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def thinning(rows, M, W, cost):
    """Choose the better conditional score at each binary decision."""
    n = len(M)
    q = BETA * TILT
    factors = [tuple(1 - p / BETA for p in row) for row in rows]
    suffix = [(ONE,) * n]
    for row in reversed(factors):
        suffix.append(tuple(x * (1 - q + q * y)
                            for x, y in zip(suffix[-1], row, strict=True)))
    assert tuple(W) == suffix.pop()
    weight = (ONE,) * n
    selected = 0
    for row in factors:
        future = tuple(x * y for x, y in zip(suffix.pop(), M, strict=True))
        candidate = tuple(x * y for x, y in zip(weight, row, strict=True))
        if dot(candidate, future) - cost >= dot(weight, future):
            weight = candidate
            selected += 1
    assert all(0 <= x <= 1 for x in weight)
    assert dot(weight, M) - cost * selected >= dot(W, M) - cost * q * len(rows)
    if dot(W, M) > cost * q * len(rows):
        assert dot(weight, M) > 0
        assert cost * selected <= sum(max(0, x) for x in M)


def path_check(path, mass, powers, retain, delay, span, conditional, observed):
    n = len(retain)
    Z, W = [ONE] * n, [ONE] * n
    loss, stale, M = [F(0)] * n, [F(0)] * n, [F(0)] * n
    rows = []
    mask = [retain[x] for x in path]
    for t, (s, found) in enumerate(windows(mask, delay, span), 1):
        key = t, path[:s]
        row = []
        for v in range(n):
            allowed = found and retain[v]
            raw = powers[t-s][path[s-1]][v] if allowed else F(0)
            if allowed and raw > BETA:
                observed.add("truncation")
                allowed = False
            p = raw if allowed else F(0)
            row.append(p)
            before, after = int(v not in path[:t-1]), int(v not in path[:t])
            past = int(v not in path[:s])
            y = (before - after) * allowed
            j = before - after - y
            error = p * (past - before)
            stale[v] += error
            loss[v] += j + error
            if error:
                observed.add("delay")
            z = Z[v]
            Z[v] *= 1 - p
            W[v] *= 1 - TILT * p
            active = z > ETA
            if not active:
                observed.add("stop")
            h = ONE / Z[v] if active else F(0)
            assert 0 <= h <= 2 / ETA
            prior = conditional.setdefault((key, v), [p, h, past, F(0)])
            assert prior[:3] == [p, h, past]
            prior[3] += mass * (y - p * past)
            assert (before / z - after / Z[v]) * Z[v] == y - p * past + j + error
            M[v] += h * (y - p * past)
        assert sum(row) <= 1
        rows.append(row)
    for v in range(n):
        assert 0 < W[v] ** 2 <= Z[v] ** 3
        assert stale[v] <= span * BETA
        assert W[v] <= int(v not in path) + F(1, 2) + loss[v] + W[v] * M[v]
    assert sum(W) <= n - len(set(path)) + n * F(1, 2) + sum(loss) + dot(W, M)
    thinning(rows, M, W, F(1, 50))


def check_chain(pi, kernel, observed):
    n = len(pi)
    states = range(n)
    powers = {1: kernel}
    for t in range(2, 9):
        powers[t] = multiply(powers[t - 1], kernel)
    for x, y in product(states, repeat=2):
        assert pi[x] * kernel[x][y] == pi[y] * kernel[y][x]
        for u in range(2, 9):
            assert (powers[u][x][y] * powers[u][y][x]
                    <= powers[2][x][x] * powers[2][y][y])
        assert sum(2**i * powers[2**i][x][x] for i in (1, 2, 3)) <= (
            4 * (1 + sum(matrix[x][x] for matrix in powers.values())))
    conditional = {}
    total = 0
    for path in product(states, repeat=6):
        mass = probability(pi, kernel, path)
        assert mass == probability(pi, kernel, path[::-1])
        if not mass:
            continue
        total += mass
        for retain in ((True, True, True), (True, False, True)):
            path_check(path, mass, powers, retain, 2, 4,
                       conditional.setdefault(retain, {}), observed)
    assert total == 1
    for group in conditional.values():
        assert all(item[-1] <= 0 for item in group.values())


def main():
    if not __debug__:
        raise RuntimeError("Run without Python optimization so assertions execute.")
    patterns()
    observed = set()
    for pi, kernel in chains():
        check_chain(pi, kernel, observed)
    assert observed == {"delay", "stop", "truncation"}
    print("Exact window, path, reversal, product and thinning checks passed.")


if __name__ == "__main__":
    main()
