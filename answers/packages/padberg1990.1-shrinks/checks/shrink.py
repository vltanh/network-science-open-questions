"""Independent finite tests for path bounds, contraction order and transport."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial, log
from random import Random


def matrix(n, values):
    a = {i: dict.fromkeys(range(n), 0) for i in range(n)}
    for (i, j), value in zip(combinations(a, 2), values, strict=True):
        a[i][j] = a[j][i] = value
    return a


def cuts(a):
    for k in range(1, len(a)):
        for side in combinations(a, k):
            if 0 in side:
                yield side, sum(a[i][j] for i in side for j in a if j not in side)


def bound(a, i, j):
    return a[i][j] + sum(min(a[i][k], a[j][k]) for k in a)


def join(a, i, j):
    del a[j][j]
    for k in list(a):
        if k != j:
            w = a[k].pop(j)
            if k != i:
                a[i][k] += w
                a[k][i] += w
    del a[j]


def trials(a, q):
    """Return the trials in the order required by Section 4."""
    d = {i: sum(row.values()) for i, row in a.items()}
    direct, triangles, path = set(), set(), set()
    for i, j in combinations(a, 2):
        c = a[i][j]
        if not c:
            continue
        if min(d[i], d[j]) <= 2*c:
            direct.add((i, j))
        for k in a:
            if not (a[i][k] and a[j][k]):
                continue
            if all(d[i] <= 2*(c + a[i][k]*(not flag)) or
                   d[j] <= 2*(c + a[j][k]*flag) for flag in (False, True)):
                triangles.add((i, j))
                break
        if bound(a, i, j) >= q:
            path.add((i, j))
    return direct, triangles, path


def trace(a):
    """Compare every contraction to explicit cuts and all single-witness trials."""
    optimum = min(w for _, w in cuts(a))
    d = lambda i: sum(a[i].values())
    q = min(map(d, a))
    seen = set()
    while len(a) > 1:
        direct, triangles, paths = trials(a, q)
        first = direct | triangles
        eligible = first or paths
        if eligible:
            i, j = min(eligible)
            seen.add("direct" if (i, j) in direct else
                     "triangle" if first else "paths")
        else:
            i, j = list(a)[:2]
            q = min(q, min(w for s, w in cuts(a) if j not in s))
            seen.add("flow")
        join(a, i, j)
        if len(a) > 1:
            q = min(q, d(i))
            assert min(q, min(w for _, w in cuts(a))) == optimum
        else:
            assert q == optimum
    return seen


def screens():
    """Enumerate a row alphabet including equality and zero columns."""
    hits = False
    for row in product(product(range(3), repeat=2), repeat=4):
        x, y = zip(*row)
        groups = ((0, 1), (2, 3))
        score = sum(max(0, sum(x[i]-y[i] for i in g)) for g in groups)
        for h in range(5):
            for hub in combinations(range(4), h):
                loss = sum(max(0, x[i]-y[i]) for i in range(4) if i not in hub)
                loss += max(0, sum(x[i]-y[i] for i in hub))
                assert score - 2*h <= loss
                hits |= 0 < 2*h < score
    assert hits


def frontier(a):
    """Track monotone marks by block identity and compare with all witnesses."""
    blocks = {i: frozenset((i,)) for i in a}
    marks = set()
    mergers = 0
    while len(a) > 1:
        tail = [i for i in a if i]
        degree = {i: sum(a[i].values()) for i in a}
        direct, triangles, paths = trials(a, min(degree.values()))
        fresh = set()
        for i, j in combinations(tail, 2):
            c = a[i][j]
            if c:
                for u, v in ((i, j), (j, i)):
                    if degree[u] - 2*a[u][0] <= 2*c:
                        fresh.add((blocks[u], blocks[v]))
        assert marks <= fresh
        marks = fresh
        if direct:
            i, j = min(direct)
            assert not i
        else:
            active = {(u, v) for u, v in combinations(tail, 2)
                      if (blocks[u], blocks[v]) in marks
                      and (blocks[v], blocks[u]) in marks}
            assert triangles == active
            if active:
                i, j = min(active)
                mergers += 1
            else:
                assert all((0, v) in paths for v in tail)
                i, j = 0, tail[0]
        marks = {pair for pair in marks if blocks[i] not in pair and blocks[j] not in pair}
        blocks[i] |= blocks.pop(j)
        join(a, i, j)
    return mergers


def route(a, s, t, cutoff):
    """Send a maximum flow and check the resulting edge loads and divergences."""
    if sum(a[s].values()) > sum(a[t].values()):
        s, t = t, s
    inside = [i for i in a if i not in (s, t)]
    f = {i: dict.fromkeys(a, Q()) for i in a}

    def send(i, j, amount):
        f[i][j] += amount
        f[j][i] -= amount

    send(s, t, a[s][t])
    spaces = {i: a[t][i] for i in inside if a[t][i]}
    for i in inside:
        x = a[s][i]
        send(s, i, x)
        while x:
            j = next(iter(spaces))
            z = min(x, spaces[j])
            spaces[j] -= z
            if not spaces[j]:
                del spaces[j]
            x -= z
            send(j, t, z)
            if i != j:
                common = [k for k in inside if min(a[i][k], a[j][k]) >= cutoff]
                if not common:
                    return False
                share = Q(z, len(common))
                for k in common:
                    send(i, k, share)
                    send(k, j, share)
    if any(abs(f[i][j]) > a[i][j] for i in a for j in a):
        return False
    assert all(sum(f[i].values()) == 0 for i in inside)
    assert sum(f[s].values()) == sum(a[s].values()) == -sum(f[t].values())
    return True


def index(p, n):
    """The expectation is rational. Use the logarithm only in the final test."""
    rho = 1 - 2*p/3
    variance = p/3 - p*p/4
    previous = p/2
    mass = [Q(1)]
    for h in range(1, 600):
        mass = [(1-p)*x + p*y for x, y in zip(mass+[0], [0]+mass)]
        value = p * sum(m/factorial(j+2) for j, m in enumerate(mass))
        assert value <= rho*previous
        if float(n*rho*value**2/(8*variance)) <= log(n):
            alternate = sum(comb(h, j)*p**(j+1)*(1-p)**(h-j)/factorial(j+2)
                            for j in range(h+1))
            assert value == alternate
            return h
        previous = value
    raise ArithmeticError("index outside test range")


def sample(seed, n, p):
    """Evaluate early hub candidates. The horizon is illustrative."""
    rng = Random(seed)
    scale = 2**24
    a = matrix(n, (rng.randrange(1, scale+1) if j == i+1 or rng.random() < p else 0
                   for i, j in combinations(range(n), 2)))
    d = {i: sum(a[i].values()) for i in a}
    q = min(d.values())
    calls = []
    for h in range(1, 17):
        assert min(sum(row.values()) for row in a.values()) > 4*h*scale
        chosen = None
        for i in a:
            if i and a[0][i]:
                loss = sum(max(0, a[i][j] - a[0][j]) for j in a if j)
                assert d[i]-loss == bound(a, i, 0)
                if d[i]-loss >= q:
                    chosen = i
                    break
        if chosen is None:
            chosen = next(i for i in a if i)
            calls.append(h)
        join(a, 0, chosen)
    return calls


def main():
    screens()
    seen = set()
    for values in product((0, 1), repeat=10):
        seen.update(trace(matrix(5, values)))
    for values in product((0, 1, 2), repeat=6):
        seen.update(trace(matrix(4, values)))
    seen.update(trace(matrix(6, [1]*15)))
    seen.update(trace(matrix(6, (int(i < 3 <= j)
                                 for i, j in combinations(range(6), 2)))))
    assert seen == {"direct", "triangle", "flow", "paths"}
    for w in (16, 17, 18, 19):
        assert frontier(matrix(21, (w if not i else 1
                                    for i, j in combinations(range(21), 2)))) == {16: 1, 17: 2, 18: 1, 19: 0}[w]
    rng = Random(137)
    flow = matrix(96, (rng.randrange(1, 101) for _ in range(comb(96, 2))))
    for j in range(1, 7):
        assert route(flow, 0, j, 50)
        join(flow, 0, j)
    assert not route(matrix(4, (0, 1, 0, 0, 1, 0)), 0, 1, 1)
    for p in (Q(1, 4), Q(1, 2), Q(1)):
        print("p", p, "indices at powers 6, 18, 36",
              [index(p, 10**k) for k in (6, 18, 36)])
    for p in (Q(1, 2), Q(1)):
        print("sample p", p, "hub rejections at", sample(19, 512, p))
    print("Finite checks passed.")


if __name__ == "__main__":
    main()
