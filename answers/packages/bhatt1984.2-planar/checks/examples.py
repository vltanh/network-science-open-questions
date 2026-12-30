"""Exact finite checks for the grid construction and its lower bound."""

from fractions import Fraction as F
from itertools import permutations, product
from random import Random

rng = Random(305)


def weights():
    for n in (1, 31, 32, 33, 75, 1000):
        a = [rng.randrange(101) for _ in range(n)]
        b = [rng.randrange(101) for _ in range(n)]
        for side in (a, b):
            scale = max(1, sum(side), 32 * max(side))
            side[:] = [F(j, scale) for j in side]
        dx = dy = F(0)
        for x, y in zip(a, b):
            sign = -1 if dx * x + dy * y > 0 else 1
            dx, dy = dx + sign * x, dy + sign * y
        assert max(sum(a) + abs(dx), sum(b) + abs(dy)) <= F(5, 4)


def margins():
    # Fractions of the mass square root in each child.
    for g1, g2, p, k, v in product(
            (0, 20, 50, 75, 79), (0, 20, 50, 75, 79),
            (0, 1, 99, 100, 400, 10000), (F(0), F(1, 1000)), (0, 20, 100)):
        g, t, z = 100, 1000, 200
        if g1*g1 + g2*g2 + v*v > g*g:
            continue
        for u in (F(0), F(3, 8), F(1, 2), F(5, 8), F(1)):
            if g <= p and not F(3, 8) <= u <= F(5, 8):
                continue
            p1, p2 = p*u + 2*k, p*(1-u)
            y = g*p + p*p
            x = 2*g*g + z + y
            x1 = F(19, 10)*g1*g1 + g1*p1 + p1*p1
            x2 = F(19, 10)*g2*g2 + g2*p2 + p2*p2
            delta = F(t + z + v*v + y, 1000*x)
            left = (1-delta)**2 * x
            share = max(F(1, 100), x1 / left)
            assert share <= F(99, 100) and (1-share)*left >= x2
            assert 20000*delta*(2*g+p) >= v+k+p


def line(a, b, edges):
    x, y = a
    dx, dy = b[0]-x, b[1]-y
    assert not dx or not dy
    for _ in range(abs(dx) + abs(dy)):
        z = (x + (dx > 0) - (dx < 0), y + (dy > 0) - (dy < 0))
        e = tuple(sorted(((x, y), z)))
        assert e not in edges
        edges.add(e)
        x, y = z


def band():
    # Both banks use the very same entrance columns.
    for s in permutations(range(6)):
        for pairs in range(4):
            for exit_side in ("left", "top", "right", "bottom"):
                edges = set()
                for i, pin in enumerate(s):
                    col = pin % 3
                    row = pin + 1
                    line((col, 0 if pin < 3 else 7), (col, row), edges)
                    if i < 2*pairs:
                        link = 4 + i//2
                        line((col, row), (link, row), edges)
                        if i % 2:
                            line((link, s[i-1]+1), (link, row), edges)
                    elif exit_side == "right":
                        line((col, row), (20, row), edges)
                    else:
                        dest = 0 if exit_side == "bottom" else 20
                        if exit_side == "left":
                            dest -= i
                        line((col, row), (10+i, row), edges)
                        line((10+i, row), (10+i, dest), edges)
                        if exit_side == "left":
                            line((10+i, dest), (0, dest), edges)


def erasure(h, ell):
    # Shapes for arbitrary bijections and deletions of tracks or seam edges.
    def shape(i, size):
        return (size << ((h-i+1)//2), size << ((h-i)//2))

    n = (1 << (h+1)) - 1
    dep = lambda j: j.bit_length()-1
    choices = []
    pin = {}
    for j in range(1, n+1):
        w, s = shape(dep(j), ell)
        choices += [(j, 'r', i) for i in range(s)]
        choices += [(j, 'c', i) for i in range(w)]
        if j > 1:
            pin[j] = rng.sample(range(w), w)
            choices += [(j, 'l', i) for i in range(w)]
    marked = set(rng.sample(choices, (ell-1)//32))
    rows, cols = {}, {}
    keep = (3*ell+3)//4
    for j in range(1, n+1):
        w, s = shape(dep(j), ell)
        w1, s1 = shape(dep(j), keep)
        children = (2*j, 2*j+1) if 2*j <= n else ()
        rows[j] = [i for i in range(s) if (j, 'r', i) not in marked and
                   all((a, 'l', i) not in marked and (a, 'c', pin[a][i])
                       not in marked for a in children)][:s1]
        if j == 1:
            cols[j] = [i for i in range(w) if (j, 'c', i) not in marked][:w1]
        else:
            cols[j] = sorted(pin[j][r] for r in rows[j//2])
        assert len(set(rows[j])) == s1 and len(set(cols[j])) == w1
        assert all((j, 'c', c) not in marked for c in cols[j])
        if not children:
            assert 16*len(cols[j])*len(rows[j]) >= 9*ell**2


def levels():
    for h in range(65):
        total = sum(F(3, 4)**i*(i+1) for i in range(h+1))
        assert total == 16 - F(3, 4)**(h+1)*(16+4*(h+1))
        # Single-route traffic at a mesh edge is bounded by 2^(-i) / height.
        for i in range(h+1):
            height = 1 << ((h-i)//2)
            assert F(4 * 2**h, 4**i * height**2) <= 9*F(3, 4)**(2*i)
    for h, ell in product(range(7), (1, 3, 31, 32, 33, 129, 257)):
        erasure(h, ell)


if __name__ == "__main__":
    weights()
    margins()
    band()
    levels()
    print("Balance, margins, band wiring, mesh erasure and level bounds passed.")
