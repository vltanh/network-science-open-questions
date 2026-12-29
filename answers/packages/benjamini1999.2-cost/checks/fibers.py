"""Exact checks on the tree of cyclic fibers and its two edge densities."""
from fractions import Fraction as F
from itertools import product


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


def cover(k):
    # K(h,h) has A on vertices 0,1 in each part. Missing port vertices
    # are indexed by the opposite endpoint. Every B choice is tested.
    h = k+1
    base = set(range(h))
    ports = [base - {i} for i in range(h)]
    for e in (F(0), F(1, 5), F(1, 2), F(1)):
        for selected in product(range(2), repeat=2*(h-2)):
            edges = 0
            for i in range(h):
                for j in range(h):
                    if i < 2 and j < 2:
                        edges += len(ports[i])*len(ports[j])*(1-e)
                    elif (i < 2) != (j < 2):
                        a, b = min(i, j), max(i, j)
                        offset = 0 if i >= 2 else h-2
                        chosen = selected[offset+b-2]
                        use = ports[chosen] if a == chosen else base-ports[chosen]
                        assert use <= ports[a]
                        edges += len(use)*len(ports[b])
            degree = F(edges, h*h)
            assert degree == 2*k*(1-F(2, h*h))-4*F(k*k, h*h)*e


if __name__ == "__main__":
    star_subsets()
    for k in range(2, 8):
        local(k)
        cover(k)
    print("Fiber, charge, tree and cover checks passed.")
