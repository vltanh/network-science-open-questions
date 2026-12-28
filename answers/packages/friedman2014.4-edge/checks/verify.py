"""Rooted polygon gluings and trace checks by independent trajectory enumeration."""

from fractions import Fraction as Q
from itertools import product
from math import comb, factorial

from first import first, trace


def rooted(i):
    """Pair all sides of the oriented polygon in a fixed starting order."""
    n = 6*i
    count = loops = 0

    def visit(available, tags):
        nonlocal count, loops
        if not available:
            if len(set(tags)) == 2*i:
                count += 1
                loops += sum(tags[k] == tags[k-1] for k in range(n))//2
            return
        a = available[0]
        for t in range(1, len(available)):
            b = available[t]
            rest = available[1:t]+available[t+1:]
            for c, d in ((b, (b+1) % n), ((b+1) % n, b)):
                u = tags.copy()
                for x, y in ((a, c), ((a+1) % n, d)):
                    j, k = u[x], u[y]
                    if j == k:
                        continue
                    if u.count(j) + u.count(k) > 3:
                        break
                    u = [j if v == k else v for v in u]
                else:
                    visit(rest, u)

    visit(list(range(n)), list(range(n)))
    return count, loops


def formula(i):
    if i % 2 == 0:
        a = i//2
        return Q(256**a*factorial(3*a), 12**a*factorial(a))
    h = (i+1)//2
    c = Q(3*2**(3*h-2)*factorial(h), factorial(2*h))
    c *= sum(Q(comb(2*j, j), 16**j) for j in range(h))
    return Q(factorial(6*h-2), factorial(3*h-1))*(Q(1, 12**h*factorial(h)) + c/6**h)


def partitions(k, prefix=(0,)):
    if len(prefix) == k:
        yield prefix
    else:
        for value in range(2+max(prefix)):
            yield from partitions(k, prefix+(value,))


def contribution(word, pos, fixed, parity):
    functions = {}
    for x, a, b in zip(word, pos, pos[1:]+pos[:1], strict=True):
        if not fixed and x % 2:
            x, a, b = x-1, b, a
        fun = functions.setdefault(x, {})
        if fun.setdefault(a, b) != b:
            return 0, 0
        if fixed and fun.setdefault(b, a) != a:
            return 0, 0
    v = max(pos)+1
    e = 0
    correction = -comb(v, 2)
    for fun in functions.values():
        if fixed:
            tips = sum(i == j for i, j in fun.items())
            if tips > parity:
                return 0, 0
            constraints = (len(fun)+tips)//2
            e += constraints
            correction += constraints*(constraints-parity)
        else:
            if len(set(fun.values())) != len(fun):
                return 0, 0
            e += len(fun)
            correction += comb(len(fun), 2)
    assert e >= v
    return int(e == v), correction if e == v else int(e == v+1)


def trajectory_test(d, fixed, parity, maximum):
    answer = first(d, fixed, parity, maximum)
    for k in range(1, maximum+1):
        c0 = c1 = 0
        patterns = list(partitions(k))
        for word in product(range(d), repeat=k):
            if any(word[i-1] == (word[i] if fixed else word[i] ^ 1) for i in range(k)):
                continue
            for pos in patterns:
                a, b = contribution(word, pos, fixed, parity)
                c0 += a
                c1 += b
        assert c0 == sum(trace(d, fixed, l) for l in range(1, k+1) if k % l == 0)
        assert c1 == answer[k], (d, fixed, parity, k, c1, answer[k])


def main():
    for i in (1, 2):
        c, loops = rooted(i)
        assert c == formula(i) and loops == 6*i*formula(i-1)
        print("order", i, "rooted", c, "marked loops", loops)
    assert formula(3) == 3885
    for d, fixed, b in ((4, False, 0), (3, True, 0), (3, True, 1),
                        (4, True, 0), (4, True, 1)):
        trajectory_test(d, fixed, b, 6)
    print("Trajectory checks passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    main()
