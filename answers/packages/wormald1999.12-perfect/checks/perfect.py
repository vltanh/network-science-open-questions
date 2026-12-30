"""Deterministic finite checks for the perfect factorization calculation."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import exp, factorial, isclose, log, prod


def pairings(xs):
    if not xs:
        yield ()
        return
    for k in range(1, len(xs)):
        for rest in pairings(xs[1:k] + xs[k+1:]):
            yield ((xs[0], xs[k]),) + rest


def links(pairs):
    return {x: y for a, b in pairs for x, y in [(a, b), (b, a)]}


def cycles(left, right):
    """Words of alternating edges measured by starting slots in the left matching."""
    assert left.keys() == right.keys()
    unseen = set(left)
    while unseen:
        x = start = min(unseen)
        word = []
        while True:
            word.append(x)
            unseen.remove(x)
            unseen.remove(left[x])
            x = right[left[x]]
            if x == start:
                break
        yield word


def parts(left, right):
    return tuple(sorted(map(len, cycles(left, right))))


def fall(n, k):
    return prod(n-i for i in range(k))


def moments():
    for n in (2, 4, 6, 8, 10):
        all_pairs = list(map(links, pairings(tuple(range(n)))))
        counts = [Counter(parts(all_pairs[0], a)) for a in all_pairs]
        assert sum(c[n//2] for c in counts) == 2**(n//2-1)*factorial(n//2-1)
        for b in product(range(3), repeat=3):
            length = sum(i*t for i, t in enumerate(b, 1))
            if 2*length > n:
                continue
            mean = Fraction(sum(prod(fall(c[i], t) for i, t in enumerate(b, 1))
                                for c in counts), len(counts))
            formula = Fraction(fall(n//2, length)*2**length,
                               prod(n-2*i+1 for i in range(1, length+1))
                               * prod((2*i)**t for i, t in enumerate(b, 1)))
            assert formula == mean


def triple():
    """Compare the repeated ABCB rule with a free bijection of the B sides."""
    for m in (2, 4):
        left = tuple(range(m))
        right = tuple(range(m, 2*m))
        center = tuple(range(2*m, 4*m))
        exterior = links((x, x+2*m) for x in range(2*m))
        word_counts = Counter()
        projected = Counter()
        labels = 'A'*m + 'C'*m + 'B'*(2*m)
        for x, y, z in product(pairings(left), pairings(right), pairings(center)):
            words = [''.join(labels[v] for v in seq)
                     for seq in cycles(links(x+y+z), exterior)]
            valid = all(len(w) % 4 == 0 and w in ('ABCB'*(len(w)//4+1))
                        for w in words)
            exchange = all((a < 3*m) != (b < 3*m) for a, b in z)
            assert valid == exchange
            if valid:
                typ = tuple(sorted(len(w)//4 for w in words))
                word_counts[typ] += 1
                b = links(z)
                pi = {v: b[v+2*m]-2*m for v in right}
                assert typ == parts(links(x), links((pi[a], pi[c]) for a, c in y))
        for x, y in product(list(pairings(left)), repeat=2):
            projected[parts(links(x), links(y))] += factorial(m)
        assert projected == word_counts


def small_graphs(n, d):
    """Count ordered perfect factorizations and pairs by labelled graph."""
    all_pairs = list(pairings(tuple(range(n))))
    match = list(map(links, all_pairs))
    eligible = {(i, j) for i, j in combinations(range(len(match)), 2)
                if parts(match[i], match[j]) == (n//2,)}
    by_graph = Counter()
    for args in combinations(range(len(match)), d):
        if all(edge in eligible for edge in combinations(args, 2)):
            graph = tuple(sorted(e for i in args for e in all_pairs[i]))
            assert len(set(graph)) == d*n//2
            by_graph[graph] += factorial(d)
    single = sum(by_graph.values())
    double = sum(v*v for v in by_graph.values())
    print(f'n={n}, d={d}, ordered={single}, ordered pairs={double}')
    return single, double


def grid():
    """Fix the first perfect factorization, then count admissible second marks."""
    for n, d in [(4, 3), (6, 3), (6, 4), (8, 3)]:
        first, second = small_graphs(n, d)
        matchings = list(map(links, pairings(tuple(range(n)))))
        partners = [i for i, a in enumerate(matchings) if parts(a, matchings[0]) == (n//2,)]
        assert len(partners) == 2**(n//2-1)*factorial(n//2-1)
        ways = common = 0
        for rest in combinations(partners, d-1):
            rows = [matchings[i] for i in (0,)+rest]
            if any(parts(a, b) != (n//2,) for a, b in combinations(rows, 2)):
                continue
            ways += 1

            def extend(v, perms):
                if v == n:
                    cols = [dict() for _ in range(d)]
                    for u in range(n):
                        for j in range(d):
                            cols[perms[u][j]][u] = rows[j][u]
                    return int(all(parts(a, b) == (n//2,) for a, b in combinations(cols, 2)))
                return sum(extend(v+1, perms+[pi]) for pi in permutations(range(d))
                           if all(rows[i][v] > v or perms[rows[i][v]][i] == pi[i]
                                  for i in range(d)))

            common += factorial(d)*extend(1, [tuple(range(d))])
        factor = len(matchings)*factorial(d-1)
        assert (first, second) == (ways*factor, common*factor)
        assert first > 0


def splice(A, x, y):
    B = {a: b for a, b in A.items() if a not in {x, y}}
    if A[x] != y:
        B[A[x]], B[A[y]] = A[y], A[x]
    return B


def accidents():
    all_pairs = list(map(links, pairings(tuple(range(8)))))
    for A, B in product(all_pairs, repeat=2):
        for x in [0, 1]:
            bad = {B[A[x]], A[B[x]], A[B[A[x]]], B[A[B[x]]]}
            old = {i for i in A if A[i] == B[i]}
            for y in range(x+1, 8):
                if y in bad or A[x] == y or B[x] == y:
                    continue
                U, V = splice(A, x, y), splice(B, x, y)
                shared = sum(U[i] == V[i] for i in U)
                forecast = len(old) - 2*((x in old)+(y in old)) + 2*(x in old and y in old)
                assert shared == forecast


def correction():
    for d in range(3, 24):
        r = d-1
        c = d*r//2
        total = sum((r if i % 2 else r*r)**2/(2*i*r**i) for i in range(1, 201))
        power = c*r-c*c
        assert 4*power == -d*(d-2)*r*r
        target = -r*r/2*log(1-1/r)+power*log(1-1/r**2)
        assert isclose(target, total, rel_tol=1e-12)
    for x in (1/16, 1, 2, 5, 9, 25):
        mass = 4*exp(-x)*sum(x**(4*j)/factorial(4*j) for j in range(1, 40))
        assert 0 < mass <= 1 and 1-mass <= 6*exp(-x)


if __name__ == '__main__':
    moments()
    triple()
    accidents()
    grid()
    correction()
    print('Exact matching, marked-word and splice checks passed. Numerical series checks passed.')
