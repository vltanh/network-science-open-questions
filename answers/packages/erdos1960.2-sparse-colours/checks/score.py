"""Interval certificates for three colours. Requires python-flint 0.9.0."""

from flint import arb, ctx

ctx.prec = 128
atoms = [arb(x) / 10**6 for x in (48887, 130290, 246162, 446562, 955795)]
weights = [321689, 214423, 152772, 208200, 102916]
assert sum(weights) == 10**6 and min(weights) > 0 and all(0 < x < 1 for x in atoms)
weights = [arb(x) / 10**6 for x in weights]


def edge(d, z):
    return -d / 2 * sum(
        a * b * (1 - (1 - z) * (1 - x) * (1 - y) / 3).log()
        for a, x in zip(weights, atoms)
        for b, y in zip(weights, atoms)
    )


def score(d, z, cap=30):
    """Enclose the finite upper bound using inclusion and exclusion."""
    one = arb(1)
    table = []
    for w, x in zip(weights, atoms):
        row = [(one, one, one, one)]
        for j in range(1, cap + 1):
            prob, a, b, c = row[-1]
            row.append((prob * w * d / j, a * (2 + x) / 3, b * (1 + 2 * x) / 3, c * x))
        table.append(row)

    def accumulate(i, left, weight, a, b, c):
        if i == len(table):
            valid = 3 * (a - b) + c
            return weight * (valid + z * (1 - valid)).log()
        return sum(
            accumulate(i + 1, left - j, weight * p, a * u, b * v, c * w)
            for j, (p, u, v, w) in enumerate(table[i][: left + 1])
        )

    return accumulate(0, cap, (-d).exp(), one, one, one) + edge(d, z)


def pair_test(d):
    """Signal, conditional variance and degree-only Gaussian factor for q=3."""
    p = [(-d).exp(), d * (-d).exp(), d**2 * (-d).exp() / 2]
    a = (p[1] + 2*p[2]) / sum(p)
    w = 2*p[2] / (sum(p) + p[2])
    B = sum((i - a)**2 * p[i] for i in range(3))
    table = [
        [int(max(i, j) == 2) - w if min(i, j) < 2 else 0 for j in range(3)]
        for i in range(3)
    ]
    row = [sum(x*y for x, y in zip(p, h)) for h in table]
    b = d * sum(i * p[i] * row[i] for i in range(3))
    C = d * sum((i + 1 - a) * p[i] * row[i] for i in range(2))
    V = d/2 * sum(p[i] * p[j] * table[i][j]**2 for i in range(3) for j in range(3))
    V += d**2 * sum(p[i] * row[i+1]**2 for i in range(2))
    t = arb(4) / 3
    signal = B + t*b
    return signal, B + 2*t*C + t**2 * V - signal**2 / d, B / (1 - B/d)


def pair_certificate():
    todo = [(arb("2.77"), arb("4.6865076268"))]
    while todo:
        lo, hi = todo.pop()
        signal, var, degree = pair_test(lo.union(hi))
        if signal > 0 and var > 0 and signal**2 > arb("0.06597") * var and signal**2 > degree * var:
            continue
        assert hi - lo > arb("1e-10")
        mid = (lo + hi) / 2
        todo.extend([(lo, mid), (mid, hi)])
    print("Pair statistic variance exceeds 0.06597 and the degree-only bound.")


def certificate():
    d = arb("4.6865076268")
    hard = score(d, arb(0))
    t = arb(19)
    soft = score(arb("4.686508"), (-t).exp())
    print("Truncated upper bounds for the hard and soft scores")
    print(hard, soft)
    print("Lower bound for the limiting defect density", -soft / t)
    assert hard < -arb("1.9e-12")
    assert -soft / t > arb("1.879e-9")
    assert soft < -arb("3.5703e-8")
    b = (-d).exp() * d * (d**2 + 4*d + 2) / (d**2 + 2*d + 2)
    print("Degree statistic variance lower bound", b / (1 - b / d))
    assert b / (1 - b / d) > arb("0.056013")
    c = d / 2
    left = c
    total = arb(0)
    for i in range(1, 40961):
        right = c + arb(i) / 8192
        u = arb(1)
        for _ in range(8):
            x = 2 * right * u
            u = 1 - (1 + x) * (-x).exp()
        total += (1 / left - 1 / right) * (1 / u**2 - 1)
        left = right
    print("Core deletion variance lower sum", c**2 * total)
    assert c**2 * total > arb("0.05397")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are checked.")
    certificate()
    pair_certificate()
