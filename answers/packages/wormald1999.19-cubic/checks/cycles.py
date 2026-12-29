"""Finite transition tests and a numerical check of the degree-two intensity."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations
from math import comb, factorial


def exact(n, d, compare_offers):
    pairs = tuple(combinations(range(n), 2))

    def allowed(graph, degrees):
        return [p for p in pairs if p not in graph and max(degrees[i] for i in p) < d]

    def link(graph, degrees, p):
        return graph | {p}, tuple(t + (i in p) for i, t in enumerate(degrees))

    @cache
    def counts(graph):
        lengths = Counter()
        for length in range(3, n + 1):
            seen = Counter()
            for seq in permutations(range(n), length):
                edges = frozenset(tuple(sorted((v, seq[i - 1]))) for i, v in enumerate(seq))
                if edges <= graph:
                    seen[edges] += 1
            assert all(m == 2 * length for m in seen.values())
            lengths[length] = len(seen)
        return tuple(lengths.values())

    @cache
    def terminal(graph, degrees):
        next_pairs = allowed(graph, degrees)
        if not next_pairs:
            return {(min(degrees) == d, counts(graph)): Fraction(1)}
        law = Counter()
        for p in next_pairs:
            for outcome, mass in terminal(*link(graph, degrees, p)).items():
                law[outcome] += mass / len(next_pairs)
        return law

    law = terminal(frozenset(), (0,) * n)
    assert sum(law.values()) == 1
    if compare_offers:
        outcomes = Counter()
        for order in permutations(pairs):
            graph, degrees = frozenset(), (0,) * n
            for p in order:
                if all(degrees[i] < d for i in p):
                    graph, degrees = link(graph, degrees, p)
            outcomes[min(degrees) == d, counts(graph)] += 1
        assert law == {o: Fraction(k, factorial(len(pairs))) for o, k in outcomes.items()}
    elif (n, d) == (6, 2):
        assert {z for regular, z in law if regular} == {(2, 0, 0, 0), (0, 0, 0, 1)}
        assert all(sum((i + 3) * k for i, k in enumerate(z)) <= n for _, z in law)
    print(f"n={n}, d={d}, terminal triangle mean {sum(p*z[0] for (_,z),p in law.items())}")


def degree_two_triangles():
    """Runge-Kutta diagnostic for the scaled path system and its tail."""
    def drift(x, state):
        a, b, _ = state
        return (-a*x/(1+x) + 1, (2/(1+x) - 1)*b + 2*a, b/(2*(1+x)**3))

    def move(state, dt, change):
        return tuple(x + dt*y for x, y in zip(state, change))

    h = 1 / 64
    state = (0., 0., 0.)
    end = 1024
    for i in range(64 * end):
        x = i*h
        k1 = drift(x, state)
        k2 = drift(x+h/2, move(state, h/2, k1))
        k3 = drift(x+h/2, move(state, h/2, k2))
        k4 = drift(x+h, move(state, h, k3))
        state = move(state, h/6, (a+2*b+2*c+e for a,b,c,e in zip(k1,k2,k3,k4)))
    a, b, rho = state
    assert abs(a - 1) < 0.002 and abs(b - 2) < 0.01
    assert abs(end**3 * drift(end, state)[2] - 1) < 0.001
    estimate = rho + 1/(2*end**2)
    # Ruciński and Wormald, Ann. Appl. Probab. 7 (1997), Theorem 1.
    assert abs(estimate - 0.188735349357788830) < 1e-8
    print(f"Degree-two triangle intensity, numerical estimate {estimate:.9f}")


def path_constants():
    values = [1]
    for length in range(1, 36):
        total = sum(values[j]*values[length-1-j] for j in range(length))
        assert total * (length+1) == comb(2*length, length)
        values.append(total)


if __name__ == "__main__":
    exact(4, 2, True)
    exact(4, 3, True)
    exact(6, 2, False)
    path_constants()
    degree_two_triangles()
