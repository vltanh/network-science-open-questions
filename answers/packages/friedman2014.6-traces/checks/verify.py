"""Exact tests of the parity grid, word formulas and matching transitions."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import permutations, product
from math import ceil, factorial, prod


def grid_tests():
    for d in range(1, 41):
        indices = range(1, d + 1)
        ideal = {i: F(32 * d**3, i**2) for i in indices}
        for b in (0, 1):
            sample = {i: 2 * ceil(ideal[i] / 2) + 4 * (d-i) + b for i in indices}
            assert sum(sample.values()) <= 72 * d**3
            z = F(1, 72 * d**3)
            # At -z every numerator simultaneously attains its disk maximum.
            bound = prod(1 + z * u for u in sample.values())
            for i, u in sample.items():
                assert u % 2 == b and 32 * d <= ideal[i] <= u <= ideal[i] + 8 * d
                for j in range(i + 1, d + 1):
                    assert u - sample[j] >= ideal[i] - ideal[j] > 0
                others = [j for j in indices if i != j]
                exact = F(2 * factorial(d)**2, factorial(d-i) * factorial(d+i))
                assert prod(ideal[i] / abs(ideal[i]-ideal[j]) for j in others) == exact
                weight = prod(F(u, abs(u-sample[j])) for j in others)
                assert weight <= 2
                bound += z * u * weight * prod(1 + z * sample[j] for j in others)
            assert bound <= 8
        # Value and derivative at zero of T_d(1-2dz) by the Chebyshev recurrence.
        a, b = (1, 0), (1, -2*d)
        for _ in range(1, d):
            a, b = b, (2*b[0]-a[0], 2*b[1]-4*d*b[0]-a[1])
        assert b == (1, -2*d**3)
        for n in range(1, 4*d + 1):
            x = 1 - F(2*d, n)
            a, b = 1, x
            for _ in range(1, d):
                a, b = b, 2*x*b-a
            assert abs((1-b)*prod(1-F(i, n) for i in indices)) <= 2


@cache
def matchings(n):
    return tuple(p for p in permutations(range(n))
                 if all(p[p[i]] == i for i in range(n))
                 and sum(i == p[i] for i in range(n)) == n % 2)


def up(p):
    n = len(p)
    if n % 2:
        i = next(i for i in range(n) if p[i] == i)
        q = list(p) + [i]
        q[i] = n
        yield tuple(q)
    else:
        for i in range(n+1):
            q = list(p) + [n]
            if i != n:
                j = p[i]
                q[i], q[j], q[n] = i, n, j
            yield tuple(q)


def down(p):
    n = len(p) - 1
    q = list(p[:-1])
    if p[n] != n:
        if n % 2:
            q[p[n]] = p[n]
        else:
            i = next(i for i in range(n) if p[i] == i)
            q[p[n]], q[i] = i, p[n]
    return tuple(q)


def transition_tests():
    for n in range(1, 8):
        pairs = [(p, q) for p in matchings(n) for q in up(p)]
        assert all(down(q) == p for p, q in pairs)
        assert Counter(q for p, q in pairs) == Counter(matchings(n+1))
        assert set(Counter(down(q) for q in matchings(n+1)).values()) == {n+1 if n % 2 == 0 else 1}


# Letters +1,-1 are the two orientations of a permutation.
# Letters 2,3 stand for independent involutions.
def inv(x):
    return -x if abs(x) == 1 else x


def weight(word, parity):
    stack = []
    for x in word:
        if stack and stack[-1] == inv(x):
            stack.pop()
        else:
            stack.append(x)
    while len(stack) > 1 and stack[0] == inv(stack[-1]):
        stack = stack[1:-1]
    if not stack:
        return 1, -1
    if len(stack) == 1 and stack[0] > 1:
        return 0, parity - 1
    length = len(stack)
    periods = sum(stack[:p] * (length // p) == stack for p in range(1, length+1))
    return 0, periods - 1


def positions(length, row=(0,)):
    if len(row) == length:
        yield row
    else:
        for j in range(max(row)+2):
            yield from positions(length, row+(j,))


@cache
def patterns(word, parity):
    """Enumerate quotient patterns and collect equal rational terms."""
    terms = Counter()
    for pos in positions(len(word)):
        v = max(pos) + 1
        maps = {1: {}, 2: {}, 3: {}}
        good = True
        for x, a, b in zip(word, pos, pos[1:]+pos[:1], strict=True):
            if x == -1:
                x, a, b = 1, b, a
            mapping = maps[x]
            if mapping.setdefault(a, b) != b:
                good = False
            if x != 1 and mapping.setdefault(b, a) != a:
                good = False
        if not good or len(set(maps[1].values())) != len(maps[1]):
            continue
        poles = list(range(len(maps[1])))
        for x in (2, 3):
            fixed = sum(a == b for a, b in maps[x].items())
            if fixed > parity:
                break
            constraints = (len(maps[x]) + fixed) // 2
            poles.extend(2*j+1-parity for j in range(constraints))
        else:
            assert len(poles) >= v-1
            terms[v, tuple(sorted(poles))] += 1
    return terms


def expansion(word, b, cutoff):
    """Taylor coefficients of the expected fixed point count minus one, divided by n."""
    row = [0, -1] + [0]*(cutoff-1)
    for (v, poles), mult in patterns(word, b).items():
        start = len(poles) + 1 - v
        if start > cutoff:
            continue
        term = [0]*(cutoff+1)
        term[start] = mult
        for k in range(v):
            for j in reversed(range(1, cutoff+1)):
                term[j] -= k * term[j-1]
        for k in poles:
            for j in range(1, cutoff+1):
                term[j] += k * term[j-1]
        for j in range(cutoff+1):
            row[j] += term[j]
    return row


def mean_formula(word, n):
    result = F(-1, n)
    for (v, poles), mult in patterns(word, n % 2).items():
        if v <= n:
            result += F(mult * prod(n-j for j in range(v)), n * prod(n-a for a in poles))
    return result


def direct(words, n, two_matchings):
    """Average over independent generator values by exhaustive enumeration."""
    total = Counter()
    pairs = matchings(n)
    samples = 0
    for p in permutations(range(n)):
        inverse = tuple(p.index(i) for i in range(n))
        for h, g in product(pairs, pairs if two_matchings else (None,)):
            action = {1: p, -1: inverse, 2: h, 3: g}
            for word in words:
                total[word] -= 1
                for i in range(n):
                    j = i
                    for x in word:
                        j = action[x][j]
                    total[word] += i == j
            samples += 1
    for word in words:
        assert F(total[word], samples*n) == mean_formula(word, n), (word, n)


def trace_power(adj, power):
    size = len(adj)
    state = [[int(i == j) for j in range(size)] for i in range(size)]
    for _ in range(power):
        state = [[sum(a*b for a, b in zip(row, col, strict=True)) for col in zip(*adj)]
                 for row in state]
    return sum(state[i][i] for i in range(size))


def adjacency_tests():
    # A bridge, an ordinary loop, an independently labeled half-loop and an isolate.
    # Relabel one fiber so that the bridge has the identity permutation.
    base = [[2, 1, 0], [1, 1, 0], [0, 0, 0]]
    for k in (1, 2, 3, 4):
        old = trace_power(base, k)
        walks = Counter()
        for origin in (0, 1):
            paths = [(origin, ())]
            for _ in range(k):
                layer = []
                for site, word in paths:
                    layer.append((1-site, word))
                    for label in ((1, -1) if site == 0 else (2,)):
                        layer.append((site, word+(label,)))
                paths = layer
            walks.update(word for site, word in paths if site == origin)
        assert sum(walks.values()) == old
        for n in range(1, 5):
            total, samples = 0, 0
            for p, h in product(permutations(range(n)), matchings(n)):
                adj = [[0]*(3*n) for _ in range(3*n)]
                for i in range(n):
                    adj[i][p[i]] += 1
                    adj[p[i]][i] += 1
                    adj[i][i+n] = adj[i+n][i] = 1
                    adj[i+n][h[i]+n] += 1
                total += trace_power(adj, k) - old
                samples += 1
            predicted = sum(count * (mean_formula(word, n) if word else F(n-1, n))
                            for word, count in walks.items())
            assert F(total, samples*n) == predicted


def word_tests():
    examples = [(1,), (2,), (1, -1), (1, 1), (1, 2, 1, 2),
                (2, 3, 2, 3), (1, 2, -1), (2, 1, -1, 2),
                (1, 2, -1, 2, 3), (1, 2, 1, 2, 1, 2)]
    for b in (0, 1):
        for length in range(1, 6):
            for word in product((1, -1, 2, 3), repeat=length):
                assert tuple(expansion(word, b, 1)) == weight(word, b), (b, word)
        for word in examples:
            assert tuple(expansion(word, b, 3)[:2]) == weight(word, b)
        assert expansion((1, 1), b, 3) == [0, 1, 0, 0]
        # Uniform conjugation gives an independent copy of the matching.
        # A fixed point of the product means that the two images agree.
        for n in (18+b, 34+b):
            assert mean_formula((1, 2, -1, 2), n) == F((b-1)**2, n*(n-1))
    for n in range(1, 6):
        direct(examples, n, True)
    direct([w for w in examples if 3 not in w], 6, False)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    grid_tests()
    transition_tests()
    word_tests()
    adjacency_tests()
    print("Parity grid, interpolation, transitions and expected word traces passed.")
