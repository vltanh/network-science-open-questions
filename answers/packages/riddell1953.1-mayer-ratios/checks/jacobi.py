"""Independent moment recursions for a gas with a forbidden shell."""

from fractions import Fraction
from math import factorial

ROOTS = (1, 3, 7, 12, 17, 24, 30, 37, 44, 51, 57, 62, 67, 70, 72, 72)

SHIFTED = (2, 6, 12, 19, 27, 37, 47, 59, 70, 82, 94, 105, 116, 126, 135, 143, 149, 154, 157, 159)


def moments(b, order):
    """Differentiate exp(r q) and use q = x (exp(3q) + exp(6q) - exp(bq))."""
    values = []
    exponentials = {r: [Fraction(1)] for r in (3, b, 6)}
    for n in range(order + 1):
        values.append((n + 1) * (exponentials[3][n] + exponentials[6][n] - exponentials[b][n]))
        for r, series in exponentials.items():
            series.append(r * sum(v * series[n - i] for i, v in enumerate(values)) / (n + 1))
    return values


def inverted(b, order):
    """Lagrange inversion and the multinomial expansion."""
    result = []
    coeff = {0: 1}
    for n in range(order + 1):
        nxt = {}
        for r, x in coeff.items():
            for s, sign in ((3, 1), (6, 1), (b, -1)):
                nxt[r + s] = nxt.get(r + s, 0) + sign * x
        coeff = nxt
        result.append(Fraction(sum(c * t**n for t, c in coeff.items()), factorial(n)))
    return result


def witness(roots=ROOTS, scale=5):
    p = [1]
    for r in roots:
        p = [scale * x - r * y for x, y in zip([0] + p, p + [0])]
    return p


def leading_signs(values, n):
    rows = [[values[i + j] for i in range(n)] for j in range(n)]
    signs = []
    for i, row in enumerate(rows):
        pivot = row[i]
        assert pivot
        signs.append((signs[-1] if signs else 1) * (1 if pivot > 0 else -1))
        for other in rows[i + 1 :]:
            factor = other[i] / pivot
            for j in range(i, n):
                other[j] -= factor * row[j]
    return signs


def main():
    p = witness()
    q = witness(SHIFTED, 11)
    order = 2 * (len(q) - 1) + 1
    a = moments(4, order)
    assert a == inverted(4, order)
    rods = moments(6, order)
    assert rods == inverted(6, order)
    assert all(v == Fraction((3 * (n + 1))**n, factorial(n)) for n, v in enumerate(rods))
    assert leading_signs(rods, len(p)) == [1] * len(p)
    assert leading_signs(a, len(p)) == [1] * (len(p) - 1) + [-1]
    value = sum(x * y * a[i + j] for i, x in enumerate(p) for j, y in enumerate(p))
    print("Moment functional on the square of the witness polynomial", value)
    assert -(10**75) < factorial(32) * value < -(10**74)
    assert leading_signs(a[1:], len(q)) == [1] * (len(q) - 1) + [-1]
    shifted = sum(x * y * a[i + j + 1] for i, x in enumerate(q) for j, y in enumerate(q))
    print("Shifted moment functional", shifted)
    assert -(10**114) < factorial(41) * shifted < -(10**113)


if __name__ == "__main__":
    main()
