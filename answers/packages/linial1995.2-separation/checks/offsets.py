"""Integer checks of tie volumes and coverage for diagonally shifted grids."""

from itertools import combinations, permutations, product
from math import factorial


def det(rows):
    if not rows:
        return 1
    return sum((-1)**j * v * det([r[:j] + r[j+1:] for r in rows[1:]])
               for j, v in enumerate(rows[0]) if v)


def differences(points):
    return [tuple(b-a for b, a in zip(row, points[0])) for row in points[1:]]


def grids(d):
    # Scale physical lengths by 2d, making grid vertices even integers.
    period = 2*(d+1)
    all_colors = set(range(d+1))
    misses = []
    for u in range(period):
        absent = {c for c in all_colors if (u-2*c) % period > 2*d}
        assert len(absent) == u % 2
        misses.append(absent)
    if d <= 4:
        for v in product(range(period), repeat=d):
            assert all_colors.difference(*(misses[x] for x in v))
    for c in all_colors:
        end = 2*c + 2*d
        assert 2*c + period - end == 2
    # An extra grid unit of gap makes every placement have a common exclusion.
    for starts in combinations(range(2*d+1), d+1):
        assert any(b-a < 3 for a, b in zip(starts, starts[1:]))


def ties(d, offsets):
    """Find all transverse full ties of the offset distance minima in one period."""
    unit = 4*(d+1)
    period = unit*(d+1)
    high = max(offsets)
    free = offsets.index(high)
    fixed = [i for i in range(d+1) if i != free]
    assert 2*(high-min(offsets)) < unit
    simplices = set()
    for order in permutations(fixed):
        for sides in product((-1, 1), repeat=d):
            x = [((i + (d if side == 1 else 0))*unit + side*(high-offsets[i])) % period
                 for i, side in zip(order, sides)]
            points = []
            slopes = []
            for c, offset in enumerate(offsets):
                radius = high-offset
                base = [c*unit + period*((u-c*unit+radius)//period) for u in x]
                errors = [max(a-u, u-a-d*unit, 0) for u, a in zip(x, base)]
                if max(errors) != radius:
                    break
                if c != free:
                    slopes.append(tuple(sides[j] if order[j] == c else 0 for j in range(d)))
                points.append(tuple(a+d*unit//2 for a in base))
            else:
                assert abs(det(slopes)) == 1
                simplices.add(tuple(points))
    # The projected convex hulls must cover one period counting translates.
    total = sum(abs(det(differences(points))) for points in simplices)
    assert total >= factorial(d)*period**d
    if d <= 2:
        def contains(points, y):
            rows = differences(points)
            rhs = tuple(b-a for a, b in zip(points[0], y))
            den = det(rows)
            if not den:
                return False
            weights = [det(rows[:i] + [rhs] + rows[i+1:])*den for i in range(d)]
            return min(weights) >= 0 and sum(weights) <= den**2

        for y in product(range(0, period, unit//2), repeat=d):
            assert any(contains(points, tuple(a+b for a, b in zip(y, shifts)))
                       for points in simplices
                       for shifts in product((-period, 0, period), repeat=d))


def shear(d):
    # Affine chart from ordered coordinates, positions and free offsets.
    size = 2*d+2
    for sign in (1, -1):
        anchor = [1, -2, 3][:d]
        vertices = [anchor] + [[v + (i+2 if i == j else 0) for j, v in enumerate(anchor)]
                               for i in range(d)]
        for order in permutations(vertices):
            primal = [tuple(a-b for a, b in zip(order[i], order[i+1])) for i in range(d)]
            dual = [tuple(sign*(i+1) if i == j else 1 for j in range(d)) for i in range(d)]
            jac = [[0]*size for _ in range(size)]
            for i in range(d):
                jac[i][:d] = primal[i]
                jac[d+i][d:2*d] = dual[i]
                jac[d+i][-1] = 1
            jac[-1][-1] = jac[-2][-2] = 1
            jac[-1], jac[0] = jac[0], jac[-1]
            assert abs(det(jac)) == abs(det(differences(vertices))*det(dual))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    for d in range(1, 9):
        grids(d)
    for d in range(1, 5):
        for offsets in permutations(range(d+1)):
            ties(d, offsets)
    for d in range(1, 4):
        shear(d)
    print("Grid endpoints, gap obstructions, affine determinants and tie volumes passed.")
