"""Integer enclosures for the planted coloring tree recursion."""
from math import factorial

S = 10**116
C = 291
PLUS = (1, 1, 2, 3, 3, 4, 5, 7)
MINUS = (0, -1, -1, -2, -2, -2, -2, -3)


def divide(x, y, high):
    return (x + (y-1 if high else 0))//y


def exp_neg(x, high):
    """Input x/S, output a directed enclosure of S exp(-x/S)."""
    assert 0 <= x <= 7*S
    total = term = S
    for i in range(1, 200):
        term = divide(term*x, i*S, not high)
        total += term
    # The positive series from degree 200 is below twice that term.
    assert 2*S*7**200 < factorial(200)
    return divide(S*S, total + int(not high), high)


def scores(rates, exp_bound, high):
    """Independent Poisson weights, discarding more than 18 reports."""
    r = max(abs(w) for w in rates)*18
    row = {0: exp_bound}
    out = [0]*(2*r+1)
    out[r] = row[0]
    for k in range(1, 19):
        new = {}
        for j, value in row.items():
            for w, rate in rates.items():
                new[j+w] = new.get(j+w, 0) + value*rate
        row = {j: divide(v, S*k, high) for j, v in new.items()}
        for j, value in row.items():
            out[r+j] += value
    return out


def sums(arr):
    ret = [0]
    for v in arr:
        ret.append(ret[-1]+v)
    return ret


def gaps(a, b, flipped):
    """Mass by distinguished score and by the larger adjacent gap."""
    if flipped:
        a, b = a[::-1], b[::-1]
    x, y = sums(a), sums(b)
    bins = [[0, 0] for _ in PLUS]
    n = len(a)
    for k in range(n):
        if a[k]+b[k] == 0:
            continue
        for j in range(k+1, n):
            if a[j]+b[j] == 0:
                continue
            i = min(j-k, 8)-1
            stop = min(n, 2*j-k+1-int(flipped))
            v = y[stop]-y[j]
            bins[i][0] += a[k]*b[j]*(2*v-b[j])
            bins[i][1] += 2*b[k]*(a[j]*v+b[j]*(x[stop]-x[j+1]))
    return bins


def advance(lo, hi, high, final=False):
    rates = lo if not high else hi
    other = hi if not high else lo
    a = {w: divide(C*y, 100, high) for w, (x, y) in rates.items()}
    b = {w: divide(C*(2*x+y), 200, high) for w, (x, y) in rates.items()}
    sa = divide(C*sum(y for x, y in other.values()), 100, not high)
    sb = divide(C*sum(2*x+y for x, y in other.values()), 200, not high)
    a, b = scores(a, exp_neg(sa, high), high), scores(b, exp_neg(sb, high), high)
    if final:
        x, y = sums(a), sums(b)
        good = sum(a[k]*(y[-1]-y[k+4])**2 for k in range(len(a)-3))
        bad = sum(2*b[k]*(y[-1]-y[k+4])*(x[-1]-x[k+4]) for k in range(len(a)-3))
        return divide(good, S*S, high), divide(bad, S*S, high)
    output = {}
    for sign, weights in enumerate((PLUS, MINUS)):
        for w, (right, wrong) in zip(weights, gaps(a, b, sign)):
            old, err = output.get(w, (0, 0))
            output[w] = (old+divide(right, S*S, high), err+divide(wrong, S*S, high))
    return output


def check():
    lo, hi = ({2: (divide(106*S, 300, high), divide(194*S, 300, high))}
              for high in [False, True])
    for _ in range(50):
        lo, hi = (advance(lo, hi, high) for high in [False, True])
    lower, upper = (advance(lo, hi, high, True) for high in [False, True])
    assert 100*lower[0] >= 47*S and 100*upper[1] <= 7*S
    print("After the score rounds, true mass exceeds .47 and error is below .07")
    # Exact symmetric warning update with directed enclosures.
    for _ in range(40):
        x0 = exp_neg(divide(C*upper[1], 100, True), False)
        x1 = exp_neg(divide(C*lower[1], 100, False), True)
        y0 = exp_neg(divide(C*(2*upper[0]+upper[1]), 200, True), False)
        y1 = exp_neg(divide(C*(2*lower[0]+lower[1]), 200, False), True)
        lower = x0*(S-y1)**2//(S*S), 2*y0*(S-y1)*(S-x1)//(S*S)
        upper = (divide(x1*(S-y0)**2, S*S, True),
                 divide(2*y1*(S-y0)*(S-x0), S*S, True))
    assert 10000*lower[0] > 8286*S and 10**7*upper[1] < S
    print("After the warning rounds, true mass exceeds .8286 and error is below 1e-7")
    q = 8285*S//10000
    r = 0
    for _ in range(20):
        u = exp_neg(C*q//100, True)
        t = S-divide(u*(100*S+C*(q-r)), 100*S, True)
        assert t >= 0
        r, q = t*t//S, (S-u)**2//S
    assert 10000*r > 8286*S
    assert (S-exp_neg(C*8285*S//10**6, True))**2*10**6 > 828580*S*S
    assert (2*C)**20 < 2*10**15*100**20
    print("The block and root bounds pass")


if __name__ == "__main__":
    check()
