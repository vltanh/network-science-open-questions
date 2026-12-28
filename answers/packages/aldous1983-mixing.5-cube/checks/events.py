"""Integer lower certificates for slice and face walks on the cube."""
from collections import Counter, defaultdict
from itertools import product
from math import comb

N = 43252003274489856000
LETTERS = tuple((i, a, b) for i, a, b in product(range(3), range(4), range(4)) if a or b)
STICKERS = tuple((v, tuple(int(j == i) * v[i] for j in range(3)))
                 for v in product((-1, 0, 1), repeat=3) if sum(map(abs, v)) >= 2
                 for i in range(3) if v[i])
IDENTITY = bytes(range(48))


def turn(v, i, k):
    u, w = (i+1) % 3, (i+2) % 3
    x = list(v)
    for _ in range(k):
        x[u], x[w] = -x[w], x[u]
    return tuple(x)


def translation(letter):
    i, a, b = letter
    perm = []
    for pos, normal in STICKERS:
        r = (b, 0, a)[1+pos[i]]
        perm.append(STICKERS.index((turn(pos, i, r), turn(normal, i, r))))
    assert sorted(perm) == list(IDENTITY)
    return bytes(perm) + bytes(range(48, 256))


def kind(letter, face):
    _, a, b = letter
    return int(a*b > 0 and (face or a != b))


def recurrence(face, steps):
    # A concrete word has a letters of the first kind, b of the second.
    size = 18 if face else 27
    first, second = (6, 9) if face else (9, 6)

    def total(a, b):
        if not a+b:
            return 1
        return 3 * 2**(a+b-1) * comb(a+b, b) * first**a * second**b

    D = {(0, 0): 1}
    for t in range(1, steps+1):
        V = {}

        def old(a, b):
            return D.get((a, b), 0)

        for a in range(t+1):
            for b in range((t-a)//2 + 1):
                extra = (2*first if a+b else size) * old(a+1, b)
                if face:
                    x = old(a-1, b) + 2*old(a, b) + 3*old(a-1, b+1)
                    y = 2*old(a+1, b-1) + 4*old(a, b)
                else:
                    x = old(a-1, b) + 4*old(a, b) + 4*old(a-1, b+1)
                    y = 6*old(a+1, b-1) + 3*old(a, b)
                if a and b:
                    assert x == y
                V[a, b] = extra + (x if a else y if b else 0)
        D = V
        assert sum(v * total(*k) for k, v in D.items()) == size**t
    return D, total, size**steps


def substitutions(face):
    # Every discarded factor has a strictly smaller equivalent.
    c, d = (3, 2) if face else (2, 1)
    transform = {s: translation(s) for s in LETTERS}
    weights = {s: c + d*kind(s, face) for s in LETTERS}

    def score(w):
        return sum(weights[s] for s in w), len(w), w

    seen = {}
    bad = {}

    def record(p, w):
        old = seen.get(p)
        x = score(w)
        if old is None:
            seen[p] = x
        elif old < x:
            bad[w] = x[0] - old[0]
        else:
            assert x < old
            bad[old[2]] = old[0] - x[0]
            seen[p] = x

    # Traverse reduced words by length and then lexicographically.
    # Proper factors already excluded need no extensions for the image bound.
    front = [(IDENTITY, ())]
    for r in range(4):
        for p, w in front:
            record(p, w)
        step = []
        for p, w in front:
            if w in bad:
                continue
            for s in LETTERS:
                if w and w[-1][0] == s[0]:
                    continue
                y = w + (s,)
                if any(y[j:] in bad for j in range(1, len(y))):
                    continue
                q = p.translate(transform[s])
                if r == 3:
                    record(q, y)
                else:
                    step.append((q, y))
        front = step

    # Include the weight savings of moving a simultaneous pair of half turns
    # past a perpendicular pair, even when a shorter factor was excluded.
    def toggle(s):
        i, a, b = s
        return i, a ^ 2, b ^ 2

    half = [(i, 2, 2) for i in range(3)]
    for u, v, w in product(LETTERS, half, LETTERS):
        if u[0] != w[0] or u[0] == v[0]:
            continue
        x = (u, v, w)
        y = tuple(s for s in (toggle(u), v, toggle(w)) if s[1] or s[2])
        if score(x) > score(y):
            def apply(block):
                p = IDENTITY
                for s in block:
                    p = p.translate(transform[s])
                return p

            assert apply(x) == apply(y)
            bad[x] = max(bad.get(x, 0), score(x)[0] - score(y)[0])
    return bad


def avoid(face, forbidden, length):
    # Retain the longest suffix which is a proper forbidden prefix or one letter.
    states = {w[:j] for w in forbidden for j in range(1, len(w))}
    states |= {(s,) for s in LETTERS} | {()}
    transition = {}
    for w in states:
        next_states = Counter()
        for s in LETTERS:
            if w and w[-1][0] == s[0]:
                continue
            y = w + (s,)
            if any(y[j:] in forbidden for j in range(len(y))):
                continue
            while y not in states:
                y = y[1:]
            next_states[y, kind(s, face)] += 1
        transition[w] = next_states

    layer = {((), 0): 1}
    table = Counter()
    for i in range(length+1):
        after = defaultdict(int)
        for (w, b), multiplicity in layer.items():
            table[i-b, b] += multiplicity
            if i < length:
                for (y, t), k in transition[w].items():
                    after[y, b+t] += multiplicity * k
        layer = after
    return table


def small_test(face, bad):
    # Compare the suffix computation with literal admissibility.
    direct = Counter()
    for i in range(4):
        for w in product(LETTERS, repeat=i):
            if any(u[0] == v[0] for u, v in zip(w, w[1:])):
                continue
            if any(w[l:r] in bad for l in range(i) for r in range(l+1, i+1)):
                continue
            b = sum(kind(s, face) for s in w)
            direct[i-b, b] += 1
    assert direct == avoid(face, bad, 3)

    # Check the local move table by multiplying the elements of one axis.
    steps = [u for u in LETTERS if u[0] == 0 and kind(u, face) == 0]
    expected = [(1, 2, 3), (0, 2, 4)] if face else [(1, 4, 4), (0, 6, 3)]
    for u in LETTERS:
        if u[0]:
            continue
        row = [0, 0, 0]
        for v in steps:
            z = (0, (u[1]+v[1]) % 4, (u[2]+v[2]) % 4)
            row[1+kind(z, face) if z[1]+z[2] else 0] += 1
        assert tuple(row) == expected[kind(u, face)]


def certify(face):
    steps, target, c, d = (25, 47, 3, 2) if face else (23, 28, 2, 1)
    D, words, denominator = recurrence(face, steps)
    bad = substitutions(face)
    small_test(face, bad)
    length = (target + max(bad.values())) // c
    count = {h: avoid(face, {w for w in bad if bad[w] >= h}, length)
             for h in range(max(bad.values())+1)}
    mass = extra = capacity = 0
    for (a, b), value in D.items():
        excess = c*(a+b) + d*b - target
        if excess <= 0:
            mass += value * words(a, b)
            capacity += count[0][a, b]
        elif excess in count:
            extra += value * (words(a, b) - count[excess][a, b])
    assert 125 * ((mass + extra)*N - denominator*capacity) > 23 * denominator*N
    print("Face" if face else "Slice", steps)
    print("Base", mass, "Extra", extra, "Denominator", denominator)
    print("Capacity", capacity)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    certify(False)
    certify(True)
