"""Exact Hall pairing for lists of margins at most three. Python integers only."""

from math import comb, factorial


def divide(n, d):
    q, rem = divmod(n, d)
    if rem:
        raise ArithmeticError("Inexact division in coefficient recurrence")
    return q


def line(a, h, bound):
    """Coefficients through the requested degree of (1+u)^a (1+3u)^h."""
    prev, cur = 0, 1
    yield cur
    for b in range(bound):
        prev, cur = cur, divide((a+3*h-4*b)*cur + 3*(a+h-b+1)*prev, b+1)
        yield cur


def count(r, c):
    if any(t < 0 or t > 3 for side in (r, c) for t in side):
        raise ValueError("Supply nonnegative margins at most three")
    n = sum(r)
    if sum(c) != n:
        return 0
    a, d, u, v = r.count(2), r.count(3), c.count(2), c.count(3)
    total = 0
    triple_weight = 1
    for j in range(min(d, v)+1):
        t = n-3*j
        last = min(a+d-j, u+v-j)
        current = 0
        pair_weight = 1
        for b, (x, y) in enumerate(zip(line(a, d-j, last), line(u, v-j, last))):
            current = ((t-2*b+2)*(t-2*b+1))*current + pair_weight*(x*y)
            pair_weight *= 2*(b+1)
        # 2^j from each profile and 3^j j! from the inner product.
        total += (factorial(t-2*last)*current)*(triple_weight*comb(d, j)*comb(v, j))
        triple_weight *= 12*(j+1)
    return divide(total, 2**(a+u)*6**(d+v))


if __name__ == "__main__":
    import sys
    # Large exact answers have no fixed decimal length bound.
    sys.set_int_max_str_digits(0)
    for record in sys.stdin:
        if record.strip():
            m, q, *sums = map(int, record.split())
            if min(m, q) < 0 or m+q != len(sums):
                raise ValueError("Expected dimensions followed by both lists of margins")
            print(count(sums[:m], sums[m:]))
