"""Check marked-word trees by direct enumeration and integer arithmetic."""

from itertools import combinations, product


def all_subsets(words):
    for r in range(len(words) + 1):
        for subset in combinations(words, r):
            yield set(subset)


def families(q, initial, depth):
    """Enumerate all permitted choices of the successive marked levels."""
    root = {(q + j,) for j in range(initial)}
    yield from extend(q, [root], depth)


def extend(q, marked, depth):
    if len(marked) == depth:
        yield marked
        return
    children = [w + (a,) for w in marked[-1] for a in range(q)]
    for level in all_subsets(children):
        yield from extend(q, marked + [level], depth)


def by_letters(q, marked):
    """Use the position of the first marker to decide membership."""
    alphabet = range(q + len(marked[0]))
    result = []
    for n in range(len(marked) + 1):
        words = set()
        for w in product(alphabet, repeat=n):
            i = next((i for i, a in enumerate(w) if a >= q), n)
            if i == n or w[i:] in marked[n - i - 1]:
                words.add(w)
        result.append(words)
    return result


def check_edges(levels, ordinary):
    """Verify the suffix embeddings at every vertex of the finite tree."""
    assert levels[0] == {()}
    words = set.union(*levels)
    for n, level in enumerate(levels):
        for w in level:
            assert len(w) == n
            for i in range(n + 1):
                assert w[i:] in levels[n - i]
                assert w[:i] in levels[i]
            if n + 1 < len(levels):
                assert all((a,) + w in levels[n + 1] for a in ordinary)
    for u in words:
        image = {x: x[:len(x) - len(u)] for x in words
                 if len(x) >= len(u) and x[len(x) - len(u):] == u}
        assert image[u] == ()
        assert len(set(image.values())) == len(image)
        for x, y in image.items():
            assert y in words
            if x != u:
                assert y[0] == x[0] and y[1:] == image[x[1:]]


def exhaustive():
    for q, initial, depth in [(0, 0, 4), (0, 2, 4), (1, 2, 4), (2, 0, 4),
                              (2, 1, 4), (2, 2, 3), (3, 1, 3)]:
        for marked in families(q, initial, depth):
            levels = by_letters(q, marked)
            check_edges(levels, range(q))
            for n, m in enumerate(marked):
                assert len(levels[n + 1]) == q * len(levels[n]) + len(m)


def binary_track(n):
    return {w for w in product(range(2), repeat=n) if sum(w) <= 1}


def synchronize(words, track):
    return {tuple(zip(w, u, strict=True)) for w in words for u in track}


def products():
    q, depth = 2, 4
    marked = [{(j,) + t for j in range(q, 2 * q) for t in product(range(q), repeat=n)}
              for n in range(depth)]
    levels = by_letters(q, marked)
    for n in range(depth + 1):
        assert len(levels[n]) == (n + 1) * q**n
    pairs = [synchronize(words, binary_track(n)) for n, words in enumerate(levels)]
    check_edges(pairs, [(a, 0) for a in range(q)])
    for n, words in enumerate(pairs):
        assert len(words) == (n + 1)**2 * q**n


def sqrt_ceil(n, scale):
    """Ceiling of scale times the forward difference of the square root."""
    def enough(x):
        # Square x + scale sqrt(n) >= scale sqrt(n + 1).
        return x >= scale or (2 * x * scale)**2 * n >= (scale**2 - x**2)**2

    low, high = 0, scale
    while high - low > 1:
        mid = (low + high) // 2
        if enough(mid):
            high = mid
        else:
            low = mid
    assert enough(high) and not enough(high - 1)
    return high


def square_roots():
    for q in [2, 3, 11]:
        c, prev = 1, None
        for n in range(129):
            power = q**n
            b = sqrt_ceil(n, q * power)
            if prev is not None:
                assert b <= q * prev
            if q == 2 and n <= 8:
                assert c == (1, 4, 10, 23, 51, 110, 234, 494, 1035)[n]
                assert b == (2, 2, 3, 5, 8, 14, 26, 47, 88)[n]
            # Compare the bounds on c with sqrt(n) by squaring nonnegative sides.
            assert c >= power and (c - power)**2 >= n * power**2
            excess = (q - 1) * (c - power) - (power - 1)
            assert excess <= 0 or excess**2 <= n * ((q - 1) * power)**2
            c, prev = q * c + b, b


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions to run the checks.")
    exhaustive()
    products()
    square_roots()
    print("Marked levels, suffix embeddings, product counts and square-root bounds passed.")
