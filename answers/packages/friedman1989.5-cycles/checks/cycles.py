"""Exact finite tests for the full cycle model. Run under Python 3.11 or later."""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import isqrt, prod


def trajectories(d, depth):
    """Count trajectories by vertices and positive-generator exposure sizes."""
    cyclic = [Counter() for _ in range(depth + 1)]
    full = [Counter() for _ in range(depth + 1)]
    known = {}
    counts = [0] * d

    def closes(a, x, y):
        # A fresh pair x -> y must join different path components.
        while y != x and (a, y) in known:
            y = known[a, y]
        return y == x

    def visit(k, v, x, last, used, multiplicity):
        if k and x == 0:
            key = (v, tuple(sorted(counts)))
            full[k][key] += multiplicity
            # At first use choose a generator and its orientation canonically.
            # Hence the initial letter is 0 and its inverse is 1.
            if last != 1:
                cyclic[k][key] += multiplicity
        if k == depth:
            return
        for a in range(2 * used + int(used < d)):
            if a ^ 1 == last:
                continue
            if (a, x) in known:
                visit(k + 1, v, known[a, x], a, used, multiplicity)
                continue
            fresh = a == 2 * used
            factor = 2 * (d - used) if fresh else 1
            for y in range(v + 1):
                if (a ^ 1, y) in known or closes(a, x, y):
                    continue
                known[a, x] = y
                known[a ^ 1, y] = x
                counts[a // 2] += 1
                visit(k + 1, v + (y == v), y, a, used + fresh, multiplicity * factor)
                counts[a // 2] -= 1
                del known[a ^ 1, y], known[a, x]

    visit(0, 1, 0, -1, 0, 1)
    return cyclic, full


def falling(n, k):
    return prod(range(n - k + 1, n + 1))


def expectation(n, table):
    return sum(Fraction(count * falling(n, v), prod(falling(n - 1, a) for a in sizes))
               for (v, sizes), count in table.items())


def coefficients(table, order):
    """Expand the trajectory rational functions at infinity by integer operations."""
    result = [0] * (order + 1)
    for (v, sizes), count in table.items():
        excess = sum(sizes) - v
        assert excess >= 0
        if excess > order:
            continue
        row = [0] * (order + 1)
        row[excess] = count
        for j in range(v):
            for t in range(order, excess, -1):
                row[t] -= j * row[t - 1]
        for a in sizes:
            for j in range(1, a + 1):
                for t in range(excess + 1, order + 1):
                    row[t] += j * row[t - 1]
        result = [x + y for x, y in zip(result, row)]
    return result


def oriented(cycle):
    """Return an n-cycle and its inverse from a cyclic list starting at 0."""
    n = len(cycle)
    a, b = [0] * n, [0] * n
    for i, j in zip(cycle, cycle[1:] + (cycle[0],)):
        a[i], b[j] = j, i
    return a, b


def direct(n, d, depth):
    """Evaluate words on actual permutations, with the first fixed by relabeling."""
    choices = [oriented((0,) + tail) for tail in permutations(range(1, n))]
    start = range(n)
    reduced, cyclic, ordinary = ([0] * (depth + 1) for _ in range(3))
    for others in product(choices, repeat=d - 1):
        letters = choices[0] + sum(others, ())

        def traverse(k, images, first, last):
            if k:
                fixed = sum(i == j for i, j in enumerate(images))
                reduced[k] += fixed
                if last != first ^ 1:
                    cyclic[k] += fixed
            if k == depth:
                return
            for a, perm in enumerate(letters):
                if a ^ 1 != last:
                    traverse(k + 1, [perm[i] for i in images], a if k == 0 else first, a)

        traverse(0, start, -1, -1)
        # All walks, computed by direct adjacency powers.
        M = [[int(i == j) for j in start] for i in start]
        for k in range(1, depth + 1):
            M = [[sum(M[perm[i]][j] for perm in letters) for j in start] for i in start]
            ordinary[k] += sum(M[i][i] for i in start) - (2 * d) ** k

    size = len(choices) ** (d - 1)
    return tuple([Fraction(t, size) for t in row] for row in (cyclic, reduced, ordinary))


def check_model(d, depth):
    q, D = 2 * d - 1, 2 * d
    cyclic, full = trajectories(d, depth)
    cj = [coefficients(row, 4) for row in cyclic]
    cf = [coefficients(row, 4) for row in full]
    for k in range(1, depth + 1):
        expected = sum(q**h + d + (d - 1) * (-1)**h - D
                       for h in range(1, k + 1) if k % h == 0)
        assert cj[k][0] == expected
        for i in range(5):
            tails = sum((q - 1) * q**(t - 1) * cj[k - 2*t][i]
                        for t in range(1, (k - 1)//2 + 1))
            assert cf[k][i] == cj[k][i] + tails
    assert cf[2] == [D * (D - 2)] * 5
    for n in range(2, depth + 2):
        J, F, moments = direct(n, d, n - 1)
        radial = [1]
        for k in range(1, n):
            assert J[k] == expectation(n, cyclic[k])
            assert F[k] == expectation(n, full[k])
            nxt = [0] * (k + 1)
            for j, count in enumerate(radial):
                if j:
                    nxt[j - 1] += count
                nxt[j + 1] += count * (q if j else D)
            radial = nxt
            assert sum(radial) == D**k
            predicted = radial[0] * (n - 1) + sum(
                radial[j] * (F[j] / (D * q**(j - 1)) - 1) for j in range(1, k + 1))
            assert predicted == moments[k]
    print(f"Full and cyclic traces and moment checks agree for d={d}, k< n ≤ {depth+1}.")

def reduced_words(d, length):
    if not length:
        yield ()
        return
    for w in reduced_words(d, length - 1):
        for a in range(2*d):
            if not w or w[-1] != a ^ 1:
                yield w + (a,)


def check_shortening(d):
    shortest = {}
    for k in range(1, 7):
        for w in reduced_words(d, k):
            pure = len({a//2 for a in w}) == 1
            a, b = w[0], w[-1]
            if pure:
                short = (a,)
            elif a//2 != b//2:
                short = (a, b)
            else:
                short = (a, 2 if a < 2 else 0, b)
            assert short[0] == a and short[-1] == b
            assert all(u != v ^ 1 for u, v in zip(short, short[1:]))
            assert pure == (len({u//2 for u in short}) == 1)
            assert len(short) == shortest.setdefault((a, b, pure), k)


def path_growth(links, base_squared):
    """Test a strict lower bound by the number of nonbacktracking extensions."""
    tails = []
    for i, m in enumerate(links):
        tails.extend([i, i+1] * m)
    arcs = range(len(tails))
    row = [1] * len(tails)
    for half in range(1, 12):
        for _ in range(2):
            row = [sum(row[z] for z in arcs if tails[z] == tails[e ^ 1] and z != e ^ 1)
                   for e in arcs]
        if min(row) > base_squared ** half:
            return True
        if min(row) == max(row) == base_squared ** half:
            return False
    raise AssertionError((links, base_squared))


def check_small_degrees():
    assert not path_growth([2, 2], 3)
    assert path_growth([2, 2, 2], 3)
    assert path_growth([3, 2], 5)
    for high, low_high, high_high, limit in [
        (3, Fraction(17, 10), Fraction(7, 5), 3),
        (4, Fraction(9, 4), Fraction(7, 4), Fraction(81, 16)),
    ]:
        assert max(1, low_high) ** 2 <= limit
        for from_high in (False, True):
            for direct in range(3 - from_high):
                row = direct * high_high + high - 1 - direct
                assert row**2 <= limit * (high_high if from_high else low_high) ** 2
    for d in range(2, 20):
        for i in range(d - 1):
            assert not path_growth([i + 2], (i + 1)**2)


def check_cutoff():
    for d in range(2, 93):
        for i in range(d + 1):
            square = 6 if d == 2 and i == 2 else (i + 1)**2
            assert square**(d + 1) < (2*d - 1)**(d + 1 + i)
    for d in range(93, 2049):
        t = isqrt(2*d - 1)
        i = 35 if d < 145 else 5*(t + 1)//2
        assert i + 2 <= d
        assert (i + 1)**(2*(d + 1)) > (2*d - 1)**(d + 1 + i)
    failed = [i for i in range(92) if (i+1)**188 > 185**(94+i)]
    assert failed == [34, 35, 36]
    print("Strict numerical comparisons hold through 92. Dipole failures at 93:", failed)


if __name__ == "__main__":
    for d, depth in ((2, 6), (3, 4), (4, 3)):
        check_model(d, depth)
        check_shortening(d)
    check_small_degrees()
    check_cutoff()
