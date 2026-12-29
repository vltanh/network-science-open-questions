"""Exact combinatorics and numerical tests of the labelled spectrum."""

from collections import Counter, deque
from itertools import combinations, permutations
from math import factorial, prod

import numpy as np


TOL = 2e-8


def partitions(n, limit):
    if n == 0:
        yield ()
    for a in range(1, min(n, limit) + 1):
        for tail in partitions(n - a, a):
            yield (a, *tail)


def scalar(shape):
    n = sum(shape)
    return n * (n - 1) // 2 - sum(j - i for i, a in enumerate(shape) for j in range(a))


def dimension(shape):
    hooks = (a - j + sum(b > j for b in shape[i + 1:])
             for i, a in enumerate(shape) for j in range(a))
    return factorial(sum(shape)) // prod(hooks)


def horizontal(large, small):
    a = large + (0,) * (len(small) + 1)
    b = small + (0,) * len(large)
    return all(a[i] >= b[i] >= a[i + 1] for i in range(len(b)))


def check_shapes():
    for n in range(2, 26):
        for lam in partitions(n, n):
            j = n - lam[0]
            assert j * (n + 1 - min(j, n // 2)) <= scalar(lam) <= n * j
        for p in range(1, n // 2 + 1):
            assert scalar((n - p, p)) == p * (n - p + 1)


def matrix(n, r, weights):
    """Build separate interchange and occupied terms, and independently enumerate proposals."""
    states = list(permutations(range(n), r))
    index = {x: k for k, x in enumerate(states)}
    ordinary = np.zeros((len(states), len(states)))
    extra = np.zeros_like(ordinary)
    proposals = np.zeros_like(ordinary)
    for k, state in enumerate(states):
        for (a, b), weight in weights.items():
            nxt = tuple(b if v == a else a if v == b else v for v in state)
            ordinary[k, k] += weight
            ordinary[k, index[nxt]] -= weight
            if a in state and b in state:
                extra[k, k] += weight
                extra[k, index[nxt]] -= weight
        for i, site in enumerate(state):
            for other in range(n):
                edge = tuple(sorted((site, other)))
                if edge in weights:
                    y = list(state)
                    y[i] = other
                    if other in state:
                        y[state.index(other)] = site
                    proposals[k, index[tuple(y)]] += weights[edge]
    assert np.array_equal(proposals, proposals.T)
    mass = proposals.sum(axis=1)
    assert np.array_equal(ordinary + extra, np.diag(mass) - proposals)
    return ordinary, extra, mass


def congestion(n, weights):
    loads = Counter()
    lengths = []
    for i, j in combinations(range(n), 2):
        queue = deque([(i, [])])
        seen = {i}
        while queue:
            x, path = queue.popleft()
            if x == j:
                word = path + path[-2::-1]
                lengths.append(len(word))
                loads.update(word)
                break
            for y in range(n):
                e = tuple(sorted((x, y)))
                if y not in seen and e in weights:
                    seen.add(y)
                    queue.append((y, path + [e]))
    assert len(lengths) == n * (n - 1) // 2
    return max(lengths) * max(loads[e] / w for e, w in weights.items())


def eigenvalues(q, d):
    vals, vecs = np.linalg.eigh(d)
    basis = vecs / np.sqrt(vals)
    return np.linalg.eigvalsh(basis.T @ q @ basis)


def spectral_check(n, r, graphs):
    complete = {e: 1 for e in combinations(range(n), 2)}
    ref, center, mass = matrix(n, r, complete)
    vals, vectors = np.linalg.eigh(center)
    assert np.all(mass == r * (n - 1))
    expected = []
    groups = []
    for mu in partitions(r, r):
        basis = vectors[:, abs(vals - scalar(mu)) < TOL]
        levels = []
        for lam in partitions(n, n):
            if horizontal(lam, mu):
                levels.extend([scalar(lam)] * (dimension(mu) * dimension(lam)))
        levels = np.asarray(sorted(levels))
        assert np.max(abs(np.linalg.eigvalsh(basis.T @ ref @ basis) - levels)) < TOL
        expected.extend((levels + scalar(mu)) / (r * (n - 1)))
        groups.append((basis, levels))
    assert np.max(abs(eigenvalues(ref + center, np.diag(mass)) - sorted(expected))) < TOL
    assert abs(1 - max(expected) + min(1, r / (n - 1))) < TOL

    p = min(r, n // 2)
    matching = {(i, i + p): 1 for i in range(p)}
    h0, _, _ = matrix(n, r, matching)
    u = np.array([prod(int(i in x[:p]) - int(j in x[:p]) for i, j in matching)
                  for x in permutations(range(n), r)])
    assert u.any() and np.array_equal(h0 @ u, 2 * p * u)
    assert np.array_equal(ref @ u, p * (n - p + 1) * u)

    for weights in graphs:
        ordinary, extra, mass = matrix(n, r, weights)
        lap = matrix(n, 1, weights)[0]
        lam = np.linalg.eigvalsh(lap)
        alpha = 1 / congestion(n, weights)
        upper = min(max(weights.values()), lam[-1] / (n - p + 1))
        assert np.linalg.eigvalsh(ordinary - alpha * ref)[0] >= -TOL
        assert np.linalg.eigvalsh(upper * ref - ordinary)[0] >= -TOL
        for basis, levels in groups:
            dim = len(levels)
            d = basis.T @ np.diag(mass) @ basis
            h = basis.T @ ordinary @ basis
            s = basis.T @ extra @ basis
            actual = eigenvalues(h + s, d)
            for i, value in enumerate(levels):
                lower = eigenvalues(s + alpha * value * np.eye(dim), d)
                high = eigenvalues(s + upper * value * np.eye(dim), d)
                assert np.all(lower[:dim - i] <= actual[i:] + TOL)
                assert np.all(actual[:i + 1] <= high[dim - i - 1:] + TOL)
        full = eigenvalues(ordinary + extra, np.diag(mass))
        degrees = np.diag(lap)
        if min(degrees) == max(degrees):
            gap = (2 if n == r else 1) * lam[1] / (r * degrees[0])
            assert abs(full[1] - gap) < TOL


def parity(n, edges, r):
    initial = tuple(range(r))
    colors = {initial: 0}
    queue = deque([initial])
    while queue:
        x = queue.popleft()
        for a, b in edges:
            if a not in x and b not in x:
                continue
            y = tuple(a if v == b else b if v == a else v for v in x)
            if y not in colors:
                colors[y] = 1 - colors[x]
                queue.append(y)
            elif colors[x] == colors[y]:
                return False
    return True


def connected(n, edges):
    found = {0}
    for _ in range(n):
        for a, b in edges:
            if a in found or b in found:
                found.update((a, b))
    return len(found) == n


def test_periods(n):
    pairs = list(combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        edges = [e for i, e in enumerate(pairs) if (mask >> i) & 1]
        if not connected(n, edges):
            continue
        degrees = Counter(v for e in edges for v in e)
        for r in range(2, n + 1):
            periodic = n - r <= 1 or (max(degrees.values()) <= 2 and
                                      (len(edges) < n or (n - r) % 2 == 1))
            assert parity(n, edges, r) == periodic


if __name__ == "__main__":
    check_shapes()
    for size in range(2, 6):
        test_periods(size)
        path = {(i, i + 1): 1 for i in range(size - 1)}
        cycle = {**path, (0, size - 1): 1}
        star = {(0, i): 1 for i in range(1, size)}
        weighted = {(i, j): 1 + (3 * i + j) % 4 for i, j in combinations(range(size), 2)}
        for labels in range(1, size + 1):
            spectral_check(size, labels, [path, cycle, star, weighted])
    print("Content, spectra, shifted levels, matching and parity checks passed.")
