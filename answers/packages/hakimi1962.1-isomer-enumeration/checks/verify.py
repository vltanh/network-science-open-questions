"""Cross-check the enumeration theorem on finite fibres, including intermediate tables."""

from itertools import combinations_with_replacement, permutations
from random import Random

from degree import Pairs, minus, plus
from actions import Action, after
from isomers import isomers, tables, profiles


def spanning(p, x, positive):
    if not positive:
        return True
    seen = {positive[0]}
    for _ in positive:
        for (i, j), k in zip(p.pairs, x):
            if k and (i in seen or j in seen):
                seen.update((i, j))
    return len(seen) == len(positive)


def brute(p, d, conn):
    """Independent recursion by edge position and direct search for connectivity."""
    positive = [i for i, w in enumerate(d) if w]

    def visit(tail, edges):
        if len(edges) == len(p.pairs):
            if not any(tail) and (not conn or spanning(p, edges, positive)):
                yield tuple(edges)
            return
        i, j = p.pairs[len(edges)]
        for z in range(min(tail[i], tail[j]) + 1):
            if j == len(d) - 1 and z != tail[i]:
                continue
            r = list(tail)
            r[i] -= z
            r[j] -= z
            yield from visit(r, edges + [z])

    return set(visit(d, []))


def symmetries(types):
    return [perm for perm in permutations(range(len(types))) if after(types, perm) == types]


def closure(identity, gen):
    todo = [identity]
    seen = {identity}
    while todo:
        p = todo.pop()
        for q in gen:
            g = after(p, q)
            if g not in seen:
                seen.add(g)
                todo.append(g)
    return seen


def table_check(p, d, conn, colours=None, detailed=False):
    ground = brute(p, d, conn)
    labelled = list(p.labelled(d, conn))
    assert set(labelled) == ground and len(labelled) == len(ground)
    tags = tuple(zip(d, colours or [0] * len(d)))
    perms = symmetries(tags)

    def key(x):
        return min(p.move(g, x) for g in perms)

    expected = {key(x) for x in ground}
    out = set()
    for table in tables(d, conn, colours):
        assert table.reps
        if detailed:
            residuals = brute(p, table.prof.degrees, conn)
            relabel = symmetries(table.types)
            seen = set()
            for x, group in zip(table.reps, table.group):
                assert x in residuals and x not in seen
                seen.update(p.move(g, x) for g in relabel)
                stabilizer = {g for g in relabel if p.move(g, x) == x}
                assert stabilizer == closure(p.v, group)
            assert residuals == seen
            covered = out | {key(plus(table.prof.prefix, x)) for x in residuals}
            for x in ground:
                if key(x) not in covered:
                    assert not list(table.parses(x))
        for x in table.outputs():
            assert x in ground and key(x) not in out
            out.add(key(x))
        assert len(table.reps) <= len(d)**2 * len(out)
        if detailed:
            assert out == covered
    assert out == expected


def interval_check(p, d, conn, rng):
    ground = brute(p, d, conn)
    for x in sorted(ground)[:6]:
        floor = tuple(rng.randint(0, w) for w in x)
        acceptable = {y for y in ground if min(minus(y, floor)) >= 0}
        assert set(p.labelled(d, conn, floor)) == acceptable
        v = rng.randrange(len(d))
        done = tuple(w if i < v else z for w, z, (i, j) in zip(x, floor, p.pairs))
        rem = minus(d, p.deg(done))
        lo = [0] * len(d)
        hi = list(rem)
        for i in range(v + 1, len(d)):
            lo[i] = rng.randrange(hi[i] + 1)
            hi[i] = rng.randint(lo[i], hi[i])
        answer = any(all((w == z if i < v else lo[j] <= w-z <= hi[j] if i == v else True)
                         for w, z, (i, j) in zip(y, done, p.pairs))
                     for y in acceptable)
        assert p.interval(done, rem, v, lo, hi, conn) == answer


def auxiliary_check(p, d, rng):
    ground = brute(p, d, False)
    for x in sorted(ground)[:4]:
        floor = tuple(rng.randint(0, w) for w in x)
        extra = tuple(int(rng.randrange(4) == 0) for _ in x)
        expected = {y for y in ground if min(minus(y, floor)) >= 0
                    and spanning(p, plus(y, extra), p.v)}
        outputs = list(p.labelled(d, True, floor, extra))
        assert expected == set(outputs) and len(outputs) == len(expected)


def packet_check(p, x, y, conn):
    d = p.deg(y)
    assert p.deg(x) == d
    limit = 2 * len(d)**4 * sum(d).bit_length()
    while x != y:
        limit -= 1
        assert limit >= 0
        distance = sum(max(0, w) for w in minus(y, x))
        z, size = p.promote(x, y, conn)
        assert size > 0 and not size & (size - 1)
        assert distance <= 2 * len(d)**4 * size
        assert min(z) >= 0 and p.deg(z) == d and (not conn or p.connected(z))
        assert all(v >= min(a, b) for v, a, b in zip(z, x, y))
        assert sum(max(0, w) for w in minus(y, z)) <= distance - size
        diff = minus(z, x)
        assert sum(bool(w) for w in diff) <= 18
        assert all(any(abs(w - c * size) <= 6 for c in (-1, 0, 1)) for w in diff)
        x = z


def large():
    p = Action(4)
    m = 2**4096 - 1
    x = (m, 1, 0, 0, 1, m)
    y = (1, m, 0, 0, m, 1)
    packet_check(p, x, y, True)
    for conn in (False, True):
        assert next(p.labelled((m,) * 4, conn))
        assert next(p.labelled(p.deg(x), conn, x)) == x
        chain = list(profiles(p, (m,) * 4, conn))
        assert any(s.step and s.step[2] > 1 for s in chain)
        assert len(chain) < 200 * m.bit_length()
    assert list(isomers((m, m, m + m - 2), True)) == [(1, m - 1, m - 1)]


def main():
    rng = Random(1962)
    for n in range(2, 6):
        p = Action(n)
        for d in combinations_with_replacement(range(1, 4), n):
            auxiliary_check(p, d, rng)
            for conn in (False, True):
                table_check(p, d, conn)
                interval_check(p, d, conn, rng)
                examples = sorted(brute(p, d, conn))
                for x in examples:
                    packet_check(p, x, rng.choice(examples), conn)
    for d, species in [((2, 2, 2, 3, 3), None), ((2, 2, 2, 3, 3), "xyyzz"),
                       ((4, 3, 1, 4, 2), "axcax"), ((1, 2, 3, 1, 2, 1), None),
                       ((2,) * 6, None), ((2, 2, 2, 2, 3, 3), None)]:
        for conn in (False, True):
            table_check(Action(len(d)), d, conn, species, True)
    assert len(list(isomers([2, 2, 2, 3, 3]))) == 5
    assert len(list(isomers([2, 2, 2, 3, 3], False))) == 7
    assert len(list(Pairs(5).labelled((2, 2, 2, 3, 3), True))) == 25
    assert len(list(Pairs(5).labelled((2, 2, 2, 3, 3)))) == 29
    large()
    print("Intervals, packet paths, automorphisms, interfaces and isomer classes verified.")


if __name__ == "__main__":
    main()
