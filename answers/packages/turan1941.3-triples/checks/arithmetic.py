"""Integer checks of the class recursion, label probabilities and finite score."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product

X = ("X1", "X2", "X3")
Y = ("Y1", "Y2", "Y3")
Z = (("P", "Q", "S"), ("Z2",), ("Z3",))
V = X + ("Y1", "P", "Q", "S", "Y2", "Z2", "Y3", "Z3")
EXTRA = ("B", "D", "E")
C = {"X1", "Y1", "P"}


def red(i, j, different=True):
    if {i, j} == {"Y1", "Q"}:
        return different
    if i == j:
        return i in X + Y + ("Q", "S")
    if j in X:
        i, j = j, i
    if i in X:
        a = X.index(i)
        return j in X or j == Y[a] or any(
            j in zz and a != b for b, zz in enumerate(Z)
        )
    if j in Z[0]:
        i, j = j, i
    if i in Z[0]:
        if j in Z[0]:
            return "P" in (i, j)
        return j != "Y1"
    return {i, j}.isdisjoint({"Y1"}) and ((i in Y) != (j in Y))


def selected(classes, labels=(0, 1, 2)):
    i, j, k = classes
    a, b, c = labels
    if all(x in V for x in classes):
        return set(classes) != set(X) and (
            red(i, j, a != b) == red(j, k, b != c) == red(i, k, a != c)
        )
    if i == j == k:
        return True
    for u, v, w in ((i, j, k), (j, k, i), (k, i, j)):
        if u == v == "B" and w in C:
            return True
        if u == v == "D" and w == "E":
            return True
        if u == v == "E" and w in V and w not in C:
            return True
        if u in V and v in V and (u in C) == (v in C):
            if w == ("B" if red(u, v) == (u in C) else "D"):
                return True
    return False


def count_words(names, omit_s, depth):
    names = tuple(x for x in names if not (omit_s and x == "S"))

    def excluded(triple):
        if omit_s and {"Y1", "Q"} <= set(triple):
            return False
        return selected(triple)

    words = [()]
    for _ in range(depth):
        yield len(words)
        words = [
            word + (name,)
            for word in words
            for name in names[names.index(word[-1]) if word else 0 :]
            if not any(excluded(pair + (name,)) for pair in combinations(word, 2))
        ]


def probability(weights, modulus, enlarged):
    names = V + EXTRA if enlarged else V
    total = sum(weights)
    if enlarged:
        assert 2 * sum(weights[V.index(i)] for i in C) == total
        weights = [2 * w for w in weights] + [total] * 3
    wt = dict(zip(names, weights, strict=True))
    r = modulus
    patterns = {
        (0, 0, 0): r,
        (0, 0, 1): r * (r - 1),
        (0, 1, 0): r * (r - 1),
        (1, 0, 0): r * (r - 1),
        (0, 1, 2): r * (r - 1) * (r - 2),
    }
    hits = sum(
        wt[i] * wt[j] * wt[k] * size
        for i, j, k in product(names, repeat=3)
        for labels, size in patterns.items()
        if selected((i, j, k), labels)
    )
    return hits, (sum(weights) * r) ** 3


def score(t, e, b, c, z, data):
    """Evaluate the finite score directly from the class colouring."""
    x, y, a, ell, g, u, j = data
    q = a - x + u
    p = q - z * c
    remaining = t - b * a - c * (b * j)
    assert 0 <= p <= c and 0 <= remaining < b * j
    weights = {
        "X1": b * x,
        "X2": b * y,
        "X3": b * y,
        "Y1": t - b * a,
        "P": 0,
        "Q": b * q,
        "S": t + e - b * (u + 2 * y + 2 * ell + 2 * g),
        "Y2": b * ell,
        "Y3": b * ell,
        "Z2": b * g,
        "Z3": b * g,
    }
    assert min(weights.values()) >= 0 and sum(weights.values()) == 2 * t + e
    deviations = Counter()
    for i, w in weights.items():
        d = sum(weights[h] for h in V if red(i, h)) - int(red(i, i)) - t
        if i == "Y1":
            deviations[d] += remaining
            deviations[d - b * z] += (c - p) * b * j
            deviations[d - b * (z + 1)] += p * b * j
        elif i == "Q":
            deviations[d - b * j] += w
        else:
            deviations[d] += w
    assert sum(deviations.values()) == 2 * t + e
    return 2 * (b * x) * (b * y) ** 2 - sum(
        count * d * (d + 1 - e) for d, count in deviations.items()
    )


def endpoints(e, start, stop, data, low, high, scales):
    """Test the endpoints where the quotient c or scale b can change."""
    x, _, a, _, _, u, j = data
    q = a - x + u
    for b in scales:
        assert (start - a) // j == low
        assert (b * (stop - a) - 1) // (b * j) == high
        for c in range(low, high + 1):
            z = 1 if not e or (q == 1986 and c >= 993) else 2
            left = max(start, a + c * j) * b
            right = min(stop, a + (c + 1) * j) * b - 1
            assert left <= right
            for t in (left, right):
                rem = t - b * a - c * (b * j)
                value = score(t, e, b, c, z, data)
                if e == 0:
                    bound = b**2 * (4190554 * b - 4187996)
                    base = bound
                elif q == 1677:
                    bound = t - 2490950
                    base = bound
                else:
                    bound = 1528808 * b**3
                    coefficient = 43528808 if z == 1 else 22515064
                    base = (
                        coefficient * b**3 - 20945888 * b**2 - 1440 * b
                        + t * ((z * (z + 1) - 8) * b**2 + 4 * b - 1)
                    )
                assert value == base + z * (z + 1) * b**2 * (b * j - rem)
                assert value >= bound > 0


def check():
    assert list(count_words(V, True, 7)) == [1, 10, 55, 132, 114, 0, 0]
    assert list(count_words(V, False, 7)) == [1, 11, 66, 168, 150, 0, 0]
    assert list(count_words(V + EXTRA, True, 7)) == [1, 13, 91, 319, 534, 324, 0]
    assert list(count_words(V + EXTRA, False, 7)) == [1, 14, 105, 385, 658, 399, 0]
    five = probability(
        [136, 569, 569, 1998080, 0, 1786, 1995104, 1230, 648, 1230, 648],
        420, False,
    )
    six = probability(
        [179, 755, 755, 4997456, 2365, 2367, 4991143, 1631, 859, 1631, 859],
        576, True,
    )
    assert five == (1185407999998668228734380800, 1680000000**3)
    assert six == (3822059519999935585791366979584, 28800000000**3)
    delta5 = Fraction(1, 4) - Fraction(*five)
    delta6 = (Fraction(4, 25) - Fraction(*six)) * Fraction(5, 2) ** 3
    assert delta5 == Fraction(157285911, 560000000000000000000)
    assert delta6 == Fraction(32358282211, 768000000000000000000000)
    envelope = Fraction(162, 4) * Fraction(486, 24 * 29564**2) ** 3
    assert delta5 > 500000000 * envelope and delta6 > 80000000 * envelope
    endpoints(0, 2105000, 4210000, (94, 401, 1349, 865, 456, 1, 3349),
              628, 1256, range(1, 5))
    endpoints(1, 2500000, 3500000, (128, 535, 1803, 1155, 609, 2, 4469),
              559, 782, [1])
    endpoints(1, 3500000, 7000000, (150, 633, 2134, 1365, 719, 2, 5283),
              662, 1324, range(1, 5))
    print("Class recursion, rational weights and finite endpoint checks passed.")


if __name__ == "__main__":
    check()
