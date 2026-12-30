"""Hall pairing with a fixed margin bound via a polynomial differential identity."""

from collections import Counter
from math import factorial, prod

import powers


def plus(x, y):
    return tuple(a+b for a,b in zip(x,y))


def times(f, g):
    out = Counter()
    for x,a in f.items():
        for y,b in g.items():
            out[plus(x,y)] += a*b
    return out


def profiles(t, n, k):
    """Exponent vectors at level t for cycles of length 2 through k, mass at most n."""
    if k == 2:
        if 2*t <= n:
            yield (t,)
        return
    for a in range(min(t,(n-2*t)//(k-2))+1):
        for tail in profiles(t-a, n-k*a, k-1):
            yield tail+(a,)


def operators(d, mu, nu):
    zero = (0,)*(d-1)
    f = [{zero: 1}]
    for s in range(1,d+1):
        g = Counter()
        scale = 1
        for k in range(1,s+1):
            e = tuple(int(j == k) for j in range(2,d+1))
            for x,v in f[s-k].items():
                g[plus(x,e)] += scale*v
            scale *= s-k
        f.append(g)

    # R is the product without multiplicities. B holds a weighted logarithmic derivative times R.
    sizes = sorted({s for s in mu.keys() | nu.keys() if s >= 2})
    r = {zero: 1}
    for s in sizes:
        r = times(r, f[s])
    b1, b2 = Counter(), Counter()
    for s in sizes:
        g = {x:sum(x)*a for x,a in f[s].items()}
        for u in sizes:
            if s != u:
                g = times(g, f[u])
        for x,a in g.items():
            b1[x] += mu[s]*a
            b2[x] += nu[s]*a
    return [(x,sum(x),v,b1[x],b2[x]) for x,v in r.items() if x != zero]


def count(rows, cols):
    mu, nu = Counter(rows), Counter(cols)
    if min(mu.keys() | nu.keys(), default=0) < 0:
        raise ValueError("Supply nonnegative margins")
    n = sum(rows)
    if sum(cols) != n:
        return 0
    d = max(mu.keys() | nu.keys(), default=0)
    if d <= 3:
        return powers.count(rows,cols)
    shifts = operators(d, mu, nu)
    lag = max(s for x,s,*_ in shifts)
    layers = {0: {(0,)*(d-1): (1,1)}}
    weights = {}
    for k in range(1,d+1):
        w = [1]
        for i in range(1,n//k+1):
            w.append(w[-1]*k*i)
        weights[k] = w

    total = weights[1][n]
    for t in range(1,n//2+1):
        layer = layers[t] = {}
        for x in profiles(t,n,d):
            a = b = 0
            for y,s,v,u,h in shifts:
                if s > t:
                    continue
                prev = tuple(i-j for i,j in zip(x,y))
                left, right = layers[t-s].get(prev, (0,0))
                a += (u-(t-s)*v)*left
                b += (h-(t-s)*v)*right
            a, b = powers.divide(a,t), powers.divide(b,t)
            if a or b:
                layer[x] = a,b
            if a and b:
                m = n-sum(k*i for k,i in enumerate(x,2))
                total += a*b*weights[1][m]*prod(weights[k][i] for k,i in enumerate(x,2))
        layers.pop(t-lag,None)
    scale = prod(factorial(s)**a for s,a in (mu+nu).items())
    return powers.divide(total,scale)


if __name__ == "__main__":
    import sys
    sys.set_int_max_str_digits(0)
    for record in sys.stdin:
        if record.strip():
            m, q, *sums = map(int, record.split())
            if min(m, q) < 0 or m+q != len(sums):
                raise ValueError("Expected dimensions followed by both lists of margins")
            print(count(sums[:m], sums[m:]))
