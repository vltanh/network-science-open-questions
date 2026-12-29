"""Finite checks for random translates, periodic partitions and flag selection."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial, lcm


def shapes(n, least=1):
    if not n:
        yield ()
    for j in range(least, n+1):
        for tail in shapes(n-j, j):
            yield (j, *tail)


def budget(k, u, m):
    return k*k + (k-1)*u if m == k+1 else k*m - u


def local(k):
    h = k+1
    p = k*h - F(2*k, h)
    b = F(k**3, k*k+1)
    first, second = F(k*k, k*k+1), F(k, h)
    assert 2*b < k*k
    assert 2*b - 2*p/h == F(2*k*(k-1)**2, h*h*(k*k+1)) > 0
    for sizes in shapes(h):
        assert sum(budget(k, second, m) for m in sizes) <= p
        assert all(budget(k, first, m) <= b*m for m in sizes)
    full = (1 << h)-1
    ports = [full ^ (1 << j) for j in range(h)]
    for mask in range(1, full+1):
        m = mask.bit_count()
        for u in (first, second):
            root = u * sum(mask & z == z for z in ports)
            assert root < budget(k, u, m)
            for i, port in enumerate(ports):
                c = (mask & port).bit_count()
                f = sum(i != j and mask & z == z for j, z in enumerate(ports))
                for x in range(k+1):
                    val = x*c + u*f - u*(x == k)
                    assert val <= budget(k, u, m)
                    if x == 0:
                        assert val < budget(k, u, m)
    for n in range(1, 50):
        leaves = (k-1)*n+2
        size = h*n+k*leaves
        edges = k*k*(n+leaves-1)
        assert size == (k*k+1)*n + 2*k
        assert edges == k*k*(k*n+1)
        assert F(edges, size) < b


def star_subsets():
    # A center and its three adjacent fibers, each of size three.
    for masks in product(range(8), repeat=4):
        size = sum(x.bit_count() for x in masks)
        if size == 0:
            continue
        edges = 0
        for i in range(3):
            c = (masks[0] & (7 ^ (1 << i))).bit_count()
            x = (masks[i+1] & 6).bit_count()
            edges += c*x
        assert 5*edges < 8*size


def cover(k, n):
    """State transitions on cyclic labels. Check cuts in both directions."""
    h = k+1
    labels = range(h)
    ports = [set(labels) - {i} for i in labels]

    def subtract(sign, i):
        return (sign == 1) == (i == 0)

    def step(state, i):
        y, sign, r = state
        change = -1 if subtract(sign, i) else 1
        return (y+sign*i) % h, -sign, (r+change) % n

    def outgoing(state):
        active = [i for i in labels if step(state, i)[0] < 2]
        assert len(active) == 2
        i, = [i for i in active if subtract(state[1], i)]
        return i

    total = 0
    for state in product(labels, (-1, 1), range(n)):
        y, sign, r = state
        colors = [step(state, i)[0] for i in labels]
        assert sorted(colors) == list(labels)
        for i in labels:
            assert step(step(state, i), i) == state
            assert subtract(sign, i) != subtract(-sign, i)
        if y < 2:
            x = state
            for j in range(n):
                assert (x[2] == 0) == (j == r)
                i = outgoing(x)
                x = step(x, i)
                assert x[0] < 2 and outgoing(x) != i
            total += (r > 0)*k*k
        else:
            a, b = (colors.index(c) for c in (0, 1))
            remaining = set(labels) - ports[a]
            assert remaining <= ports[b]
            total += k*(len(ports[a])+len(remaining))
    degree = F(2*total, h*2*n*h)
    assert degree == 2*k*(1-F(2, h*h))-F(4*k*k, h*h*n)


def priorities(n, K):
    """All priority orders and mark assignments for a cycle."""
    vertices = range(n)
    candidates = [{(v-x) % n for x in K} for v in vertices]
    rho = F(len(candidates[0] & candidates[1]), len(K))
    old = new = isolated = 0
    for order in permutations(vertices):
        labels = [min(c, key=order.__getitem__) for c in candidates]
        alone = [labels[i-1] != x != labels[(i+1) % n] for i, x in enumerate(labels)]
        isolated += alone[0]
        old += (labels[0] == labels[1]) + (labels[0] == labels[-1])
        for bits in product((0, 1), repeat=n):
            moved = [labels[(i+1) % n] if bits[i] and alone[i] else labels[i]
                     for i in vertices]
            assert all(moved[i-1] == x or labels[i-1] != labels[i]
                       for i, x in enumerate(moved))
            if alone[0] and bits[0] and not bits[1]:
                assert moved[0] == moved[1]
            new += (moved[0] == moved[1]) + (moved[0] == moved[-1])
    assert F(old, factorial(n)) == 2*rho/(2-rho)
    assert F(new, 2**n) >= old+F(isolated, 4)
    outside = len(candidates[1] - candidates[0])
    assert F(isolated, factorial(n)) >= F(1, 3)**len(K)*(1-2*F(1, 3)**outside)


def selectors(q, r):
    """Greedy assignment against all deterministic choices of one member per set."""
    flags = [frozenset(A) for A in combinations(range(q), r)]
    total = sum(F(len(A & B), len(A | B)) for A in flags for B in flags)
    minimum = [min(A) for A in flags]
    assert total == sum(minimum.count(j)**2 for j in range(q))
    for choices in product(*flags):
        assert sum(choices.count(j)**2 for j in range(q)) <= total


def mixture(r, N, q):
    """Balance the multiplicities of labels with different support sizes."""
    sizes = range(max(0, 2*r-N), r+1)
    counts = {j: comb(r, j)*comb(N-r, r-j) for j in sizes}
    assert sum(counts.values()) == comb(N, r)
    assert r-1 in counts
    # Number of permutations whose selected set contains a prescribed j-set.
    width = {j: factorial(r)*factorial(q-r)*comb(q-j, r-j) for j in sizes}
    common = lcm(*(t*t for t in width.values()))
    copies = {j: common//(t*t) for j, t in width.items()}
    weights = {j: counts[j]*copies[j]*width[j]**2 for j in sizes}
    total = sum(weights.values())
    assert all(F(w, total) == F(counts[j], comb(N, r)) for j, w in weights.items())

    def mean(f):
        return sum(F(w, total)*f(j) for j, w in weights.items())

    center = mean(lambda j: j)
    assert center == F(r*r, N)
    assert mean(lambda j: j*(j-1)) == F(r*r*(r-1)**2, N*(N-1))
    assert mean(lambda j: (j-center)**2) <= r
    assert mean(lambda j: F(j, r)) == F(r, N)
    value = mean(lambda j: F(j, 2*r-j)+(j == 0))
    assert value <= center/(2*r-center)+3*r/center**2


if __name__ == "__main__":
    star_subsets()
    for k in range(2, 8):
        local(k)
        for n in range(1, 10):
            cover(k, n)
    for n in (4, 5):
        for K in ({0}, {0, 1}, {0, 2}, {0, 1, 3}):
            priorities(n, K)
    for q, r in ((4, 2), (4, 3), (5, 2), (5, 3)):
        selectors(q, r)
    for N in range(3, 17):
        for r in range(2, N):
            mixture(r, N, 2*N-1)
    print("Charge, periodic partition, priority, selector and mixture checks passed.")
