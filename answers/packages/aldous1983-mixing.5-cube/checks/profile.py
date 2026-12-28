"""Rational spectral profile and mixing bounds."""
from fractions import Fraction as Q
from itertools import product
from events import N, turn

# Rokicki, Kociemba, Davidson and Dethridge, SIAM J. Discrete Math.
# 27 (2013), Table 5.1. Every sphere used here has an exact count.
SPHERES = (1, 18, 243, 3240, 43239, 574908, 7618438, 100803036, 1332343288,
           17596479795, 232248063316, 3063288809012, 40374425656248,
           531653418284628, 6989320578825358, 91365146187124313)
CANONICAL = (1, 18, 243, 3240, 43254, 577368, 7706988, 102876480, 1373243544,
             18330699168, 244686773808, 3266193870720, 43598688377184,
             581975750199168, 7768485393179328, 103697388221736960)


def rank(x):
    v = Q(0)
    for r, (s, c) in enumerate(zip(SPHERES, CANONICAL)):
        b = Q(3, 2) * r * x
        h = 3*b/(1 + Q(3, 2)*b)
        v += max(0, s - c*h)**2 / Q(s)
    return N // v


def frames():
    start = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    acts = list(product(range(3), (1, 2, 3)))
    reached = {start: 0}
    for _ in range(2):
        for u, d in tuple(reached.items()):
            for i, k in acts:
                reached.setdefault(tuple(turn(v, i, k) for v in u), d+1)
    assert len(reached) == 24 and sum(d*d for d in reached.values()) == 65


def power_grid(step, limit, time):
    # Integral denominator for all the grid powers.
    den = 5000**(2*time)
    a = (5000-step)**(2*time)
    total = 0
    for j in range(step+1, limit+1):
        b = (5000-j)**(2*time)
        total += rank(Q(j, 5000)) * (a-b)
        a = b
    return Q(total + N*a, den)


def check():
    assert N * 12 == 2**12 * 3**8 * 479001600 * 40320
    assert len(SPHERES) == len(CANONICAL) == 16
    for r in range(3, 16):
        assert CANONICAL[r] == 12*CANONICAL[r-1] + 18*CANONICAL[r-2]
    frames()
    m = rank(Q(1, 100))
    assert m <= 2357
    positive = power_grid(50, 600, 500)
    negative = 24*N * Q(1, 3)**668
    absolute = 23*N * Q(179, 195)**1000
    total = positive + negative + absolute
    assert total < Q(133, 1000)
    print("Rank at grid start", m)
    print("Upper trace scaled by 10^9 and rounded upward", -((-total * 10**9)//1))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check()
