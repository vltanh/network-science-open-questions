"""Finite pairing, surgery, likelihood and Schur complement checks."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product


def pairs(vertices):
    if not vertices:
        yield ()
        return
    for k, v in enumerate(vertices[1:], 1):
        for tail in pairs(vertices[1:k] + vertices[k + 1:]):
            yield ((vertices[0], v),) + tail


def key(edges):
    return tuple(sorted((min(i, j), max(i, j)) for i, j in edges))


def force(m, i, j):
    mates = {v: u for a, b in m for v, u in ((a, b), (b, a))}
    if mates[i] == j:
        return m
    rest = [(a, b) for a, b in m if i not in (a, b) and j not in (a, b)]
    return key(rest + [(i, j), (mates[i], mates[j])])


def planting():
    patterns = [((0, 1),), ((0, 3), (1, 4)), ((0, 3), (1, 6), (4, 7))]
    all_pairs = list(pairs(tuple(range(12))))
    for pattern in patterns:
        outputs = Counter()
        for m in all_pairs:
            for i, j in pattern:
                m = force(m, i, j)
            outputs[m] += 1
        assert set(outputs) == {m for m in all_pairs if set(pattern) <= set(m)}
        assert len(set(outputs.values())) == 1


def cycles(n, edges):
    components = list(range(n))
    for i, j in edges:
        a, b = components[i], components[j]
        components = [b if c == a else c for c in components]
    return len(set(components))


def permutation_law(n, theta):
    law = Counter()
    for p in permutations(range(n)):
        graph = key(enumerate(p))
        law[graph] += theta ** (cycles(n, graph) - 1)
    return law


def split(d, n, parameters):
    """Sum unnormalized likelihoods over labeled stub pairings."""
    param_sets = {theta: Counter() for theta in parameters}
    for m in pairs(tuple(range(d * n))):
        e = tuple((i // d, j // d) for i, j in m)
        graph = key(e)
        for chosen in combinations(range(len(m)), n):
            part = [e[i] for i in chosen]
            deg = Counter(v for edge in part for v in edge)
            if not all(deg[v] == 2 for v in range(n)):
                continue
            complement = [edge for k, edge in enumerate(e) if k not in chosen]
            a, b = cycles(n, part), cycles(n, complement)
            for theta, law in param_sets.items():
                weight = (2 * theta[0]) ** (a - 1)
                if d == 4:
                    weight *= (2 * theta[1]) ** (b - 1)
                law[graph] += weight
    for theta, law in param_sets.items():
        first = permutation_law(n, theta[0])
        second = (permutation_law(n, theta[1]) if d == 4
                  else Counter(pairs(tuple(range(n)))))
        target = Counter()
        for x, y in product(first, second):
            target[key(x + y)] += first[x] * second[y]
        assert law.total() > 0 and target.total() > 0
        for g in target.keys() | law.keys():
            assert law[g] * target.total() == target[g] * law.total()


def deletion():
    for theta in (0, 1, 3):
        target = permutation_law(4, theta)
        output = Counter()
        for p in permutations(range(5)):
            reduced = tuple(p[4] if j == 4 else j for j in p[:4])
            output[key(enumerate(reduced))] += theta ** (cycles(5, enumerate(p)) - 1)
        assert output == Counter({g: (4 + theta) * w for g, w in target.items()})
    odd = Counter()
    for m in pairs(tuple(range(6))):
        odd[key((i, i if j == 5 else j) for i, j in m)] += 1
    assert set(odd.values()) == {1}
    assert all(sum(i == j for i, j in g) == 1 for g in odd)


def eliminate(n, N, edges, parameter):
    """Keep the first n coordinates of parameter times I minus adjacency."""
    M = [[F(parameter * (i == j)) for j in range(N)] for i in range(N)]
    for i, j in edges:
        M[i][j] -= 1
        M[j][i] -= 1
    for k in range(N - 1, n - 1, -1):
        assert M[k][k] > 0
        for i in range(k):
            if M[i][k]:
                ratio = M[i][k] / M[k][k]
                for j in range(k):
                    M[i][j] -= ratio * M[k][j]
    return [row[:n] for row in M[:n]]


def decorated(pi, s, parameter, asymmetric):
    n = len(pi[0])
    edges = []
    N = n
    for p in pi:
        for i, j in enumerate(p):
            path = [i] + list(range(N, N + s - 1)) + [j]
            N += s - 1
            edges.extend(zip(path, path[1:]))
            if asymmetric:
                edges.append((path[1], N))
                N += 1
    if asymmetric:
        edges.extend((i, N + i) for i in range(n))
        N += n
    actual = eliminate(n, N, edges, parameter)
    sigma = F(1, parameter) if asymmetric else F(0)
    # Invert the tridiagonal chain by its continuant. A leaf changes only
    # the entry at the first internal vertex.
    diagonal = [F(parameter)] * (s - 1)
    diagonal[0] -= sigma

    def det(sequence):
        a, b = F(0), F(1)
        for z in sequence:
            a, b = b, z * b - a
        return b

    tau = 1 / det(diagonal)
    sigma += len(pi) * (det(diagonal[1:]) + det(diagonal[:-1])) * tau
    assert tau > 0
    model = [[(parameter - sigma) * (i == j) for j in range(n)] for i in range(n)]
    for p in pi:
        for i, j in enumerate(p):
            model[i][j] -= tau
            model[j][i] -= tau
    assert actual == model
    if s == 3 and not asymmetric:
        assert tau == F(1, parameter**2 - 1)
        assert sigma == 2 * len(pi) * parameter * tau


def main():
    planting()
    split(3, 4, [(0,), (1,), (2,)])
    split(4, 3, [(0, 0), (0, 2), (1, 1), (2, 3)])
    deletion()
    print("Pairing forcing, split likelihoods and deletion laws agree.")
    for pi in product(permutations(range(3)), repeat=2):
        for s, parameter, flag in product((3, 4), (4, 7), (False, True)):
            decorated(pi, s, parameter, flag)
    print("Decorated covers agree with exact Schur complements.")


if __name__ == "__main__":
    main()
