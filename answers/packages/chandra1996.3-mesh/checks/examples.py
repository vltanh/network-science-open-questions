"""Finite comparisons for traversal by columns and the killed product walk."""

from itertools import product
from math import cos, isclose, pi, sin, sqrt
from random import Random

rng = Random(1996)


def step(x, letter, k):
    i = letter // 2
    if i == len(x):
        return x
    t = list(x)
    t[i] = (t[i] + (-1 if letter % 2 else 1)) % k
    return tuple(t)


def scan(k, d):
    if d == 0:
        return [()]
    p = scan(k, d-1)
    return [x + (i,) for i in range(k) for x in (p[::-1] if i % 2 else p)]


def sweep(k, d):
    route = scan(k, d-1)
    w = []
    for i, x in enumerate(route):
        if i:
            moves = [a for a in range(2*d-2) if step(route[i-1], a, k) == x]
            assert len(moves) == 1
            w.extend(moves)
        w.extend([2*d-2]*(k-1))
    assert len(w) == k**d-1
    for _ in range(12):
        signs = {x: rng.choice((-1, 1)) for x in route}
        x, y = rng.choice(route), rng.randrange(k)
        seen = {(x, y)}
        for a in w:
            if a == 2*d-2:
                y = (y + signs[x]) % k
            x = step(x, a, k)
            seen.add((x, y))
        assert len(seen) == k**d


def vertical(word, k, d):
    x = (0,)*(d-1)
    for a in word:
        if a >= 2*d-2:
            yield x, (1 if a % 2 == 0 else -1)
        x = step(x, a, k)


def value(events, field, phi):
    z = 0
    for j in range(1, len(phi)-1):
        y = j
        for x, direction in events:
            y += direction*field[x]
            if not phi[y]:
                break
        z += phi[j]*phi[y]
    return z


def product_moment(k, d, length, field, phi):
    vertices = list(field)
    u = {(x, i, j): phi[i]*phi[j] for x in vertices
         for i in range(1, k) for j in range(1, k)}
    init = u
    for _ in range(length):
        def move(x, i, j):
            h = sum(u[step(x, a, k), i, j] for a in range(2*d-2))
            v = sum(u.get((x, i+s, j+s*field[x]), 0) for s in (-1, 1))
            return (h+v)/(2*d)
        u = {key: move(*key) for key in init}
    return sum(init[key]*u[key] for key in init)/len(vertices)


def moments(k, d, length):
    vertices = list(product(range(k), repeat=d-1))
    phi = [0.0] + [sqrt(2/k)*sin(j*pi/k) for j in range(1, k)] + [0.0]
    fields = [dict(zip(vertices, s)) for s in product((-1, 1), repeat=len(vertices))]
    mean = square = 0
    for w in product(range(2*d), repeat=length):
        events = list(vertical(w, k, d))
        z = sum(value(events, f, phi) for f in fields)/len(fields)
        mean += z
        square += z*z
    moment = sum(product_moment(k, d, length, f, phi) for f in fields)/len(fields)
    assert isclose(mean / (2*d)**length, ((d-1+cos(pi/k))/d)**length, abs_tol=1e-11)
    assert isclose(square / (2*d)**length, moment, abs_tol=1e-11)


def discovery(k, d):
    # Fresh noninitial exits are prescribed, all other choices favor discovery.
    x = (0,)*d
    seen = {x}
    parents = {}
    ports = {}
    first = True
    t = 0
    while len(seen) < k**d:
        options = [step(x, a, k) for a in range(2*d)]
        if first and x in parents:
            y = parents[x]
        else:
            preferred = [z for z in options if z not in seen]
            y = rng.choice(preferred or options)
        if (x, y) not in ports:
            ports[x, y] = sum((x, z) in ports for z in options)
        first = y not in seen
        if first:
            parents[y] = x
        seen.add(y)
        x = y
        t += 1
    n, i = k**d, len(set(parents.values()))
    assert 2*n+i <= t+4 and n <= (2*d-1)*i+2
    assert (2*d-1)*(2*n)+n <= (2*d-1)*(t+4)+2


if __name__ == "__main__":
    for k, d in product((3, 4, 5, 8), (2, 3)):
        sweep(k, d)
        discovery(k, d)
    for args in ((3, 2, 0), (3, 2, 5), (4, 2, 4), (5, 2, 4), (3, 3, 3)):
        moments(*args)
    print("Discovery, column sweep and killed-walk moment checks passed.")
