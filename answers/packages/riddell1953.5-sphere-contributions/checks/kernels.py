"""Independent labelled counts, graph transformations and tree-polynomial checks."""

from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import factorial, prod


def vertices(edges):
    return tuple(sorted({i for e in edges for i in e}))


def degree(edges):
    return Counter(i for e in edges for i in e)


def connected(edges, keep):
    reached = {min(keep)}
    for _ in keep:
        for i, j in edges:
            if i in keep and j in keep and (i in reached or j in reached):
                reached.update((i, j))
    return reached == keep


def block(edges, order):
    keep = set(range(order))
    return connected(edges, keep) and all(connected(edges, keep - {i}) for i in keep)


def bridgeless(edges):
    keep = set(vertices(edges))
    return all(connected(edges[:i] + edges[i + 1:], keep) for i in range(len(edges)))


def edge(i, j):
    assert i != j
    return (min(i, j), max(i, j))


@cache
def canonical(edges):
    """Canonical representative and incidence automorphism order."""
    d = degree(edges)
    parts = [tuple(i for i in d if d[i] == r) for r in sorted(set(d.values()))]
    freq = Counter()
    for groups in product(*(permutations(p) for p in parts)):
        labels = {i: h for h, i in enumerate(sum(groups, ()))}
        freq[tuple(sorted(edge(labels[i], labels[j]) for i, j in edges))] += 1
    rep = min(freq)
    aut = freq[rep] * prod(factorial(t) for t in Counter(edges).values())
    return rep, aut


def suppress(edges):
    work = list(edges)
    for i, d in degree(edges).items():
        if d == 2:
            a, b = (f for f in work if i in f)
            work.remove(a)
            work.remove(b)
            work.append(edge(sum(a) - i, sum(b) - i))
    return canonical(tuple(sorted(work)))[0]


def kernels(j):
    output = {}
    for v in range(2, 2*j + 1):
        pairs = combinations(range(v), 2)
        for h in combinations_with_replacement(pairs, v + j):
            d = degree(h)
            if len(d) < v or min(d.values()) < 3 or not block(h, v):
                continue
            rep, a = canonical(h)
            output[rep] = a
    return output


def vectors(total, dim):
    for breaks in combinations(range(1, total), dim-1):
        yield tuple(r-l for l, r in zip((0,)+breaks, breaks+(total,)))


def admissible(edges, lengths):
    return all(t <= 1 for t in Counter(
        e for e, k in zip(edges, lengths) if k == 1
    ).values())


def check_counts(graphs):
    for n in range(4, 7):
        for j, table in graphs.items():
            m = n+j
            counts = Counter(
                suppress(h)
                for h in combinations(combinations(range(n), 2), m)
                if block(h, n)
            )
            if j == 1:
                assert sum(counts.values()) == factorial(n)*(n-3)*(n+2)//24
            for k, a in table.items():
                num = sum(admissible(k, x) for x in vectors(m, len(k)))
                assert counts[k]*a == factorial(n)*num
            assert set(counts) <= table.keys()


def refine(h):
    new = max(vertices(h)) + 1
    out = list(h)
    for i, d in degree(h).items():
        if d <= 3:
            continue
        path = [i] + list(range(new, new+d-3))
        new += d-3
        legs = [k for k, f in enumerate(out) if i in f]
        targets = [path[0]] + path + [path[-1]]
        for k, target in zip(legs, targets):
            out[k] = edge(target, sum(out[k])-i)
        out.extend(zip(path, path[1:]))
    return tuple(out)


def determinant(matrix):
    """Gaussian elimination over the rationals on positive definite minors."""
    total = Fraction(1)
    for i, row in enumerate(matrix):
        total *= row[i]
        for k in range(i+1, len(matrix)):
            ratio = matrix[k][i]/row[i]
            for j in range(i, len(matrix)):
                matrix[k][j] -= ratio*row[j]
    return total


def kirchhoff(h, lengths):
    v = len(vertices(h))
    lap = [[Fraction() for _ in range(v)] for _ in range(v)]
    for (i, j), t in zip(h, lengths):
        w = Fraction(1, t)
        lap[i][i] += w
        lap[j][j] += w
        lap[i][j] -= w
        lap[j][i] -= w
    return determinant([row[1:] for row in lap[1:]]) * prod(lengths)


def polynomial(h, lengths):
    keep = set(vertices(h))
    return sum(
        prod(t for i, t in enumerate(lengths) if i not in indices)
        for indices in combinations(range(len(h)), len(keep)-1)
        if connected([h[i] for i in indices], keep)
    )


def check_refinement(graphs):
    for j, table in graphs.items():
        for h in table:
            k = refine(h)
            r = len(k)-len(h)
            assert canonical(tuple(sorted(k)))[0] in table
            assert len(k) == 3*j and bridgeless(k)
            assert all(k.count(f) == 1 for f in k[len(h):])
            for lengths in (tuple(range(1, len(h)+1)), (1,)*len(h)):
                p = polynomial(h, lengths)
                assert kirchhoff(h, lengths) == p
                assert p <= kirchhoff(k, lengths+(1,)*r) <= 3**r*p


def check_marks(graphs):
    for j in (2, 3):
        singles, pairs = Counter(), Counter()
        for h, order in graphs[j-1].items():
            if len(h) != 3*(j-1):
                continue
            x = len(vertices(h))
            y = x+1
            for i, (a, b) in enumerate(h):
                keep = h[:i] + h[i+1:]
                plus = keep + ((a, x), (x, y), (x, y), (b, y))
                key = canonical(tuple(sorted(plus)))[0]
                pairs[key] += Fraction(1, 2*order)
                old = tuple(range(1, len(keep)+1))
                p = kirchhoff(keep+((a, b),), old+(10,))
                dp = kirchhoff(keep+((a, b),), old+(11,))-p
                assert kirchhoff(plus, old+(3, 2, 5, 7)) == 7*p+10*dp
            for i, k in combinations(range(len(h)), 2):
                keep = h[:i] + h[i+1:k] + h[k+1:]
                plus = keep + tuple((v, x) for v in h[i]) + tuple((v, y) for v in h[k])
                rep = canonical(tuple(sorted(plus+((x, y),))))[0]
                singles[rep] += Fraction(1, order)
        for h, order in graphs[j].items():
            if len(h) != 3*j:
                continue
            assert pairs[h]*order == sum(t == 2 for t in Counter(h).values())
            assert singles[h]*order == sum(
                h.count(e) == 1 and bridgeless(h[:i]+h[i+1:])
                for i, e in enumerate(h)
            )
        assert (pairs.keys() | singles.keys()) <= graphs[j].keys()


if __name__ == "__main__":
    graphs = {j: kernels(j) for j in (1, 2, 3)}
    assert list(graphs[1].values()) == [12]
    assert sorted(graphs[2].values()) == [8, 16, 24, 48]
    check_counts(graphs)
    check_refinement(graphs)
    check_marks(graphs)
    print("Labelled stars, marked edges, polynomial and refinement checks passed.")
