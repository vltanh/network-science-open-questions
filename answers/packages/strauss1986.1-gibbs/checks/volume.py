"""Cumulative volume, strict boundary and edge band checks using the standard library."""
from decimal import Decimal as D, getcontext
from itertools import combinations, product
from math import comb

getcontext().prec = 96
tol = D("1e-78")
zero = D(0)
one = D(1)
e = one.exp()


def close(x, y):
    assert abs(x - y) <= tol * max(abs(x), abs(y)), (x, y)


def volume(atoms, t):
    return sum((p for y, p in atoms if y < t), zero)


def weight(x, y):
    return (-max(x, y)).exp()


def grid(atoms, x, jmax):
    total = weight(x, D(jmax))
    for j in range(jmax):
        total += volume(atoms, D(j+1)) * (weight(x, D(j)) - weight(x, D(j+1)))
    return total


def check_law(atoms, m):
    close(sum(p for _, p in atoms), one)
    z = sum(p * (-y).exp() for y, p in atoms)
    a = volume(atoms, m/4)
    jmax = int((m - a.ln()).to_integral_value(rounding="ROUND_CEILING")) if a else 0

    def tail(t):
        return sum((p * (-y).exp() for y, p in atoms if t <= y), zero) / z

    for x in (zero, D("0.25"), one, m/2, m):
        for cap in (0, 1, 3, jmax):
            direct = sum(p * weight(x, D(min(int(y), cap))) for y, p in atoms)
            close(grid(atoms, x, cap), direct)
        test = grid(atoms, x, jmax) / grid(atoms, zero, jmax) if a else one
        assert tail(x) <= (e + 1) * test + tol
        assert test <= e * tail(x/4) + (-x/2).exp() + (-3*m/4).exp() + tol


def check_boundaries():
    support = [zero, D("0.999"), one, D("1.001"), D(2), D(13)]
    for values in product(range(2), repeat=len(support)):
        if any(values):
            atoms = [(y, D(v)/sum(values)) for y, v in zip(support, values) if v]
            check_law(atoms, D(8))
    check_law([(zero, D("1e-30")), (D(100), one-D("1e-30"))], D(8))


def round_band(levels, queries):
    first = {}
    result = []
    for y in levels:
        code = sum(t <= y for t in queries)
        result.append(first.setdefault(code, y))
    return result


def checked_case(n, q, exhaustive=False):
    m = comb(n, 2)
    lo, hi = (m+3)//4, m//3
    band = list(range(lo, hi+1))
    counts = [comb(m, j) for j in band]
    w = len(band)
    h = D(w)/(q+1)
    tau = (-h.sqrt()).exp()
    c = D(w)/tau
    d = [D(count).ln() + c.ln() for count in counts]
    assert D(m)/4 < d[0] < d[-1] < m
    assert all(2*a <= b for a, b in zip(counts, counts[1:]))
    low = sum(comb(m, j) for j in range(1, lo))
    assert low < counts[0]
    high = 2**m - sum(counts) - low - 1

    def f(ds, t):
        return (int(0 < t) + low * (d[0] < t) + high * (m < t)
                + sum(b for b, y in zip(counts, ds) if y < t))

    def odds(ds):
        return sum(b * (-y).exp() for b, y in zip(counts, ds))

    close(odds(d), tau)
    if exhaustive:
        probes = combinations(d[1:], q)
    else:
        probes = [[d[0], d[w//2], d[-1], D(m)][:q]]
    r = w // (2*(q+1))
    for queries in probes:
        ds = round_band(d, queries)
        assert ds == sorted(ds) and ds[0] == d[0]
        assert all(f(ds, t) == f(d, t) for t in queries)
        assert odds(ds) + tol >= (w-(q+1)*r) * D(2)**r/c
    # A deterministic adaptive transcript, with ties at the queried levels.
    def transcript(ds):
        answers = []
        pos = w//2
        for i in range(q):
            t = d[pos]
            v = f(ds, t)
            answers.append((t, v))
            pos = (pos + v + i + 1) % w
        return answers
    visits = transcript(d)
    ds = round_band(d, [t for t, _ in visits])
    assert visits == transcript(ds)
    assert odds(ds) + tol >= (w-(q+1)*r) * D(2)**r/c


if __name__ == "__main__":
    check_boundaries()
    for queries in range(5):
        checked_case(16, queries, True)
    for vertices in (32, 60, 100):
        checked_case(vertices, 4)
    print("Cumulative sums, atoms, cutoff and threshold transcripts pass.")
