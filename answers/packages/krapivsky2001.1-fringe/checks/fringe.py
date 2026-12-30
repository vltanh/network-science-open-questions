"""Exact checks of the stopped tree and its representation by counts of children."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import product


@cache
def level(k, shift=1):
    assert k > 0
    return Q(shift) + sum(Q(1, i) for i in range(1, k))


def kernel(k, shift=1):
    if not k:
        return {1: Q(1, 7), 3: Q(1, 3)}[shift]
    h = level(k, shift)
    return k * h / (h + 2 + Q(1, k))


def credit(k):
    return k * level(k) if k else Q(1, 4)


def products():
    for shift, c in ((1, Q(1, 4)), (3, Q(3))):
        total, prob = Q(0), Q(1)
        for k in range(300):
            f = kernel(k, shift)
            assert 0 < f < kernel(k + 1, shift)
            if shift == 1:
                assert f * (1 + credit(k + 1) - credit(k)) == credit(k)
            prob *= f / (1 + f)
            total += prob
            assert total == c / shift - c / level(k + 2, shift)


def histories(rate, alpha, size):
    """Retain the parent of each arriving vertex and sum birth-order probabilities."""
    stopped = defaultdict(Q)
    for parents in product(*(range(i) for i in range(1, size))):
        children = [[] for _ in range(size)]
        probability = Q(1)
        for i, parent in enumerate(parents, 1):
            weights = [rate(len(row)) for row in children[:i]]
            probability *= weights[parent] / (alpha + sum(weights))
            children[parent].append(i)
        state = tuple(sorted(map(len, children)))
        stopped[state] += probability * alpha / (alpha + sum(map(rate, state)))
    return stopped


def propagate(rate, alpha, label, affine=None):
    active = {(0,): Q(1)}
    absorbed = truncated_mean = Q(0)
    for size in range(1, 15):
        alive = sum(active.values())
        truncated_mean += alive
        stopped, after = {}, defaultdict(Q)
        for state, mass in active.items():
            assert len(state) == size and sum(state) == size - 1
            weights = list(map(rate, state))
            unit = mass / (alpha + sum(weights))
            stopped[state] = alpha * unit
            for degree, multiplicity in Counter(state).items():
                successor = list(state)
                successor.remove(degree)
                successor.extend([0, degree + 1])
                after[tuple(sorted(successor))] += multiplicity * unit * rate(degree)
        if size <= 8:
            assert stopped == histories(rate, alpha, size)
        p = sum(stopped.values())
        absorbed += p
        assert alive - sum(after.values()) == p > 0
        assert absorbed + sum(after.values()) == 1
        if affine is not None:
            r = affine / alpha
            assert p == (1 - r) / ((size - r) * (size + 1 - r))
        if rate is kernel:
            assert size * p <= 7 * alive
            remainder = sum(value * (1 + Q(4, 3) * sum(map(credit, state)))
                            for state, value in after.items())
            assert truncated_mean + remainder == Q(4, 3)
        if size in (1, 2, 8, 14):
            print(f"{label:12s} s={size:2d}  mass={float(p):.10f}  "
                  f"survival={float(alive):.10f}")
        active = after


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable exact comparisons.")
    products()
    propagate(kernel, Q(1), "harmonic")
    propagate(lambda k: kernel(k, 3), Q(1), "unit mass")
    for u, v in [(1, 0), (1, 1), (2, 5)]:
        propagate(lambda k: Q(u + v * k), Q(u + v), f"{u}+{v}k", Q(v))
