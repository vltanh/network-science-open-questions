"""Deterministic checks against exhaustive cuts and deletion sets."""

import argparse
from collections import Counter
from copy import deepcopy
from itertools import combinations, permutations, product
from random import Random

from certificate import check
from coupled import cycle, layers
from examples import matrix, patches, stairs
from flow import Assignment
from hierarchy import analyze, find_deletion, Hierarchy, violated
from partition import cut
from solve import solve
from trade import improve, nearby, swap_gain, Trades


def assignments(k, n, canonical=False):
    """Choose each block by its members, independently of the search."""
    labels = [0] * (k*n)

    def blocks(left, i):
        if i == k - 1:
            for v in left:
                labels[v] = i
            yield tuple(labels)
            return
        for row in combinations(left, n):
            if canonical and min(left) != row[0]:
                continue
            for v in row:
                labels[v] = i
            yield from blocks(sorted(set(left).difference(row)), i+1)

    yield from blocks(list(range(k*n)), 0)


def direct(w, p):
    return sum(2*w[u][v] for u in range(len(p)) for v in range(u) if p[u] != p[v])


def stats(p, q):
    changes = [a for a, b in zip(p, q) if a != b]
    return len(changes), len(set(changes))


def optimum(w, k, n):
    return min(direct(w, q) for q in assignments(k, n, True))


def valid(w, vertices):
    return not any(violated(w, *four) for four in combinations(vertices, 4))


def deletion_number(w):
    order = range(len(w))
    for d in order:
        if any(valid(w, ordinary) for ordinary in combinations(order, len(w)-d)):
            return d
    return 0


def check_case(w, k, n, p):
    best = optimum(w, k, n)
    short = improve(w, p)
    expected = deletion_number(w)
    proof = solve(w, p)
    assert check(w, p, proof) == best
    assert len(proof["exceptional"]) == expected
    if expected:
        assert find_deletion(w, expected-1) is None
    assert (short is None) == (expected > 1)
    if short is not None:
        q = short["labels"]
        assert Counter(p) == Counter(q) and stats(p, q)[0] <= n+1
        assert (direct(w, q) < direct(w, p)) == (best < direct(w, p))
    if not expected:
        caps = pair_maxima(w, p)
        assert direct(w, p) - best <= (n//2)*sum(caps.values())
    return proof


def pair_maxima(w, p):
    caps = Counter()
    for u, v in combinations(range(len(p)), 2):
        q = list(p)
        q[u], q[v] = p[v], p[u]
        pair = tuple(sorted((p[u], p[v])))
        caps[pair] = max(caps[pair], direct(w, p) - direct(w, q))
    return caps


def sharp_examples():
    for k, n in ((2, 1), (2, 3), (2, 4), (3, 2), (3, 3), (4, 2), (5, 2)):
        w, p, target = patches(k, n)
        best = optimum(w, k, n)
        assert best == direct(w, target)
        caps = pair_maxima(w, p)
        assert direct(w, p) - best == (n//2)*sum(caps.values()) == 2*(n//2)
        assert check(w, p, solve(w, p)) == best
    for k, n in ((3, 2), (3, 3), (4, 2), (3, 4), (4, 3), (5, 2)):
        w, p = stairs(k, n)
        start = direct(w, p)
        limits = (n+1, min(k, n+1))
        assert swap_gain(w, p, k)[0] == 0
        assert check(w, p, solve(w, p)) == start - 2
        assert stats(p, improve(w, p)["labels"]) == limits
        for q in assignments(k, n):
            gain = start - direct(w, q)
            if gain > 0:
                moved, active = stats(p, q)
                assert gain == 2 and moved >= limits[0] and active >= limits[1]
    for k, n in ((3, 25), (7, 17), (28, 4)):
        w, p = stairs(k, n)
        assert stats(p, improve(w, p)["labels"]) == (n+1, min(k, n+1))


def random_tree(vertices, rng):
    parts = [frozenset([v]) for v in vertices]
    coefficients = {}
    while len(parts) > 1:
        root = parts.pop(rng.randrange(len(parts))) | parts.pop(rng.randrange(len(parts)))
        if rng.randrange(4):
            coefficients[root] = rng.randint(1, 8)
        parts.append(root)
    offsets = {v: 2*rng.randint(-12, 9) for v in vertices}
    return Hierarchy(tuple(vertices), offsets, coefficients)


def tree_weight(tree, u, v):
    return ((tree.twice_offset[u] + tree.twice_offset[v]) // 2
            - sum(c for group, c in tree.coefficient.items() if u in group and v in group))


def arbitrary_trade(rng, k, n):
    size = k*n
    source = random_tree(range(1, size), rng)
    w = matrix(size, lambda u, v: rng.randint(-10, 23) if u == 0 else tree_weight(source, u, v))
    tree = analyze(w, range(1, size))
    tree.check(w)
    # Sort by all container memberships, outermost first, to get consecutive clusters.
    chain = sorted(tree.coefficient, key=len, reverse=True)
    order = sorted(tree.vertices, key=lambda v: [v in group for group in chain])
    blank = set(rng.sample(order, n-1))
    p = [0]*size
    for j, v in enumerate(v for v in order if v not in blank):
        p[v] = 1 + j % (k-1)
    engine = Trades(tree, 0, w, p)
    seen = set()
    before = cut(w, p)
    conditional = {}
    if size <= 10:
        # Each unlabeled assignment represents every ordering of its ordinary colors.
        for labels in assignments(k, n, True):
            assert labels[0] == 0
            companions = frozenset(v for v in tree.vertices if labels[v] == 0)
            val = direct(w, labels)
            conditional[companions] = min(conditional.get(companions, val), val)
        assert conditional[frozenset(blank)] == before
    for gain, a, b in engine.candidates():
        assert (a, b) not in seen
        seen.add((a, b))
        q = engine.recolor(a, b)
        assert Counter(q) == Counter(p)
        assert {v for v in tree.vertices if q[v] == 0} == blank.difference({a}) | {b}
        assert cut(w, q) == before - gain
        if conditional:
            assert direct(w, q) == conditional[frozenset(blank.difference({a}) | {b})]
        assert stats(p, q)[0] <= n+1
        for group in tree.coefficient:
            counts = Counter(q[v] for v in group)
            row = [counts[i] for i in range(1, k)]
            assert max(row) - min(row) <= 1
    assert len(seen) == (n-1)*(size-n)
    if n*k <= 10:
        check_case(w, k, n, p)


def stable_witness(w, old, k, n):
    # Use direct cuts for the graph of label pairs requiring coverage.
    before = direct(w, old)
    edges = set()
    for u, v in combinations(range(k*n), 2):
        labels = old.copy()
        labels[u], labels[v] = labels[v], labels[u]
        if direct(w, labels) < before:
            edges.add((old[u], old[v]))

    def works(deleted):
        occupied = {old[v] for v in deleted}
        return (all(i in occupied or j in occupied for i, j in edges)
                and valid(w, sorted(set(range(k*n)).difference(deleted))))

    d = next(d for d in range(k*n+1)
             if any(map(works, combinations(range(k*n), d))))
    proof = solve(w, old, d, stable=True)
    assert works(proof["exceptional"]) and len(proof["exceptional"]) == d
    assert check(w, old, proof) == optimum(w, k, n)
    assert len(proof["optimum"]["moved"]) <= d*n*n
    if d:
        assert solve(w, old, d-1, stable=True) is None


def verify_proximity(w, old, target, deleted, k, n):
    tree = analyze(w, sorted(set(range(k*n)).difference(deleted)))
    tree.check(w)
    assert swap_gain(w, old, k, {old[v] for v in deleted})[0] == 0
    improved = nearby(tree, deleted, old, target, k, n)
    assert Counter(improved) == Counter(old)
    assert direct(w, improved) <= direct(w, target)
    assert stats(old, improved)[0] <= len(deleted)*n*n
    return improved


def random_proximity(rng, k, n, d, occupied):
    # Give the ordinary blocks equitable loads in a tree independent of the solver.
    reserve = list(range(occupied))
    slots = reserve.copy()
    extra = [i for i in reserve for _ in range(n-1)]
    rng.shuffle(extra)
    slots.extend(extra[:d-occupied])
    slots.extend(extra[d-occupied:])
    old = slots + [0] * ((k-occupied)*n)
    deleted = set(range(d))
    tree = random_tree(range(d, k*n), rng)
    chain = sorted(tree.coefficient, key=len, reverse=True)
    free = sorted(range(occupied*n, k*n), key=lambda v: [v in group for group in chain])
    for i, v in enumerate(free):
        old[v] = occupied + i % (k-occupied)
    w = matrix(k*n, lambda u, v: rng.randrange(-500, 501) if u in deleted
               else tree_weight(tree, u, v))
    target = old.copy()
    rng.shuffle(target)
    verify_proximity(w, old, target, deleted, k, n)


def pairwise(w, labels, k, n):
    # For each pair, all contributions involving outside vertices stay fixed.
    blocks = [{v for v, i in enumerate(labels) if i == j} for j in range(k)]
    for left, right in combinations(blocks, 2):
        before = sum(w[u][v] for u in left for v in right)
        union = sorted(left | right)
        for tail in combinations(union[1:], n-1):
            first = {union[0], *tail}
            second = (left | right) - first
            assert before <= sum(w[u][v] for u in first for v in second)


def coupled_examples():
    for k, n, d in ((3, 2, 5), (4, 2, 3), (5, 2, 4), (4, 3, 2), (5, 3, 4),
                    (8, 3, 4), (8, 6, 5), (9, 7, 12), (18, 4, 2), (28, 4, 8)):
        w, old, target, deleted = cycle(k, d) if n == 2 else layers(k, n, d)
        assert len(deleted) <= d and Counter(old) == Counter(target)
        for u, v in combinations(range(k*n), 2):
            assert 0 < w[u][v] == w[v][u]
        for u, v, z in combinations(range(k*n), 3):
            a, b, c = sorted((w[u][v], w[v][z], w[z][u]))
            assert a + b >= c
            if not set(deleted).intersection((u, v, z)):
                assert b == c
        assert all(w[v][v] == 0 for v in range(k*n))
        pairwise(w, old, k, n)
        start = direct(w, old)
        near = verify_proximity(w, old, target, deleted, k, n)

        def lower(labels):
            moved, touched = stats(old, labels)
            assert 48*moved >= min(k*n, d*n*n) and 48*touched >= min(k, d*n*n)
            assert start - direct(w, labels) == 2
            if n == 2:
                assert touched >= min(k, d)
            else:
                q, h = min(k//4, d//2), (n-1)//2
                m = k-2*q
                p = min(m//2, q*h)
                assert moved >= h*p and touched >= 2*q + min(m, h*p)

        lower(target)
        lower(near)
        if k*n <= 12:
            proof = solve(w, old)
            assert check(w, old, proof) == start - 2
            for labels in assignments(k, n, True):
                if direct(w, labels) < start:
                    for perm in permutations(range(k)):
                        lower([perm[i] for i in labels])


def verify_convex(rng):
    # Independent unary costs and quotas, including empty labels.
    for size in range(1, 8):
        tree = random_tree(range(size), rng)
        vertices = tree.vertices
        for _ in range(8):
            k = 3
            fees = [[rng.randrange(-150, 200) for _ in range(k)] for _ in vertices]
            task = Assignment(tree, fees, k)
            labels = [rng.randrange(k) for _ in vertices]
            optimum_labels, pi, tau = task.solve(dict(enumerate(labels)))
            quota = Counter(labels)

            def cost(q):
                return (sum(fees[v][q[v]] for v in vertices)
                        + sum(c * sum(q[v] == q[u] for u in s for v in s)
                              for s, c in tree.coefficient.items()))

            brute = min(cost(q) for q in product(range(k), repeat=size) if Counter(q) == quota)
            assert cost(optimum_labels) == brute
            for v in vertices:
                prices = [fees[v][i] - pi[i] + sum(tau[s][i] for s in task.paths[v])
                          for i in range(k)]
                assert prices[optimum_labels[v]] == min(prices)


def corruption_tests(rng):
    k, n = 3, 3
    p = [v//n for v in range(n*k)]
    w = matrix(len(p), lambda u, v: rng.randrange(-60, 60))
    proof = check_case(w, k, n, p)
    corrupt = deepcopy(proof)
    corrupt["placements"].pop()
    reject(w, p, corrupt)
    w, p = stairs(k, n)
    proof = solve(w, p)
    for key in ("gain", "offset", "pi", "tau", "labels"):
        corrupt = deepcopy(proof)
        test = corrupt["placements"][0]
        if key == "gain":
            corrupt["optimum"]["ordered_gain"] += 1
        elif key == "offset":
            corrupt["offsets_doubled"][0] += 1
        elif key == "pi":
            test["pi"][0] += 10**8
        elif key == "tau":
            test["tau"][0][0] += 10**8
        else:
            test["labels"][0] = 1
        reject(w, p, corrupt)


def reject(w, start, proof):
    try:
        check(w, start, proof)
    except ValueError:
        return
    raise AssertionError("Accepted a corrupted certificate")


def main():
    if not __debug__:
        raise SystemExit("Run without Python optimization so assertions are enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exhaustive", action="store_true", help="include all binary six-vertex graphs")
    rng = Random(197001)
    args = parser.parse_args()
    sharp_examples()
    print("Sharp examples and all relabelings passed", flush=True)
    for k, n in ((1, 1), (1, 5), (5, 1), (2, 3), (3, 2), (3, 3), (4, 2)):
        for _ in range(10):
            p = [v//n for v in range(k*n)]
            rng.shuffle(p)
            w = matrix(len(p), lambda u, v: rng.randint(-10, 10))
            check_case(w, k, n, p)
            tree = random_tree(range(len(p)), rng)
            w = matrix(len(p), lambda u, v: tree_weight(tree, u, v))
            check_case(w, k, n, p)
    for _ in range(25):
        for k, n in ((3, 3), (4, 2), (4, 5), (6, 7)):
            arbitrary_trade(rng, k, n)
    print("Signed instances, deletions and all prescribed trades passed", flush=True)
    w = matrix(8, lambda u, v: {(0, 1): -1, (0, 2): 1}.get((u, v), 0))
    stable_witness(w, [3, 3, 2, 2, 1, 1, 0, 0], 4, 2)
    for k, n in ((3, 2), (4, 2), (3, 3)):
        for _ in range(12):
            w = matrix(k*n, lambda u, v: rng.randrange(-7, 8))
            p = [v//n for v in range(k*n)]
            rng.shuffle(p)
            stable_witness(w, p, k, n)
        # Every restriction here is four-point, but a swap can improve the incumbent.
        w, p, _ = patches(k, n)
        stable_witness(w, p, k, n)
    coupled_examples()
    for _ in range(15):
        for task in ((9, 2, 2, 1), (14, 3, 2, 2), (20, 5, 3, 2),
                     (11, 3, 4, 4), (5, 4, 6, 2), (4, 3, 4, 4)):
            random_proximity(rng, *task)
    print("Linked pairs, all pair repartitions and proximity passed", flush=True)
    verify_convex(rng)
    corruption_tests(rng)
    print("Convex assignment and certificate checks passed", flush=True)
    families = [(4, (-1, 0, 1))]
    if args.exhaustive:
        families.append((6, (0, 1)))
    for size, alphabet in families:
        edges = list(combinations(range(size), 2))
        p = [v // 2 for v in range(size)]
        for weights in product(alphabet, repeat=len(edges)):
            table = dict(zip(edges, weights))
            w = matrix(size, lambda u, v: table[u, v])
            check_case(w, size // 2, 2, p)
        print("Exhaustive family passed", size, alphabet, flush=True)


if __name__ == "__main__":
    main()
