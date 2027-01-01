"""Integer checks for the independent rotation, padding and replication arguments."""

from collections import Counter
from functools import cache
from itertools import permutations, product
from math import comb, prod


def removals(nums, k):
    """Pick k labelled entries to decrement, collecting equal sorted outcomes."""
    if not nums:
        if k == 0:
            yield (), 1
        return
    a = nums[0]
    m = nums.count(a)
    for j in range(max(0, k-len(nums)+m), min(m if a else 0, k)+1):
        head = (a-1,)*j + (a,)*(m-j)
        for tail, n in removals(nums[m:], k-j):
            yield head+tail, n*comb(m, j)


@cache
def tournaments(s):
    if not s:
        return 1
    n = len(s)
    if s[0] < 0 or s[-1] >= n or sum(s) != comb(n, 2):
        return 0
    # Opponents who beat the first vertex lose one win on deleting it.
    return sum(mult*tournaments(t) for t, mult in removals(s[1:], n-1-s[0]))


@cache
def tables(r, c):
    if not r:
        return int(not sum(c))
    return sum(mult*tables(r[1:], t) for t, mult in removals(c, r[0]))


def query(r, c, p):
    m, l = len(r), len(c)
    s = [i+p*d for i, d in enumerate(r)]
    s += [(p-1)//2+p*((l-1)//2)+m-d for d in c for _ in range(p)]
    return tuple(sorted(s))


def check_small():
    for n in range(6):
        raw = Counter()
        edges = [(i, j) for i in range(n) for j in range(i)]
        for winners in product(*edges):
            raw[tuple(winners.count(i) for i in range(n))] += 1
        for s, a in raw.items():
            assert tournaments(tuple(sorted(s))) == a
    assert tournaments((2,)*5) == 24
    for m, l, p in [(0, 3, 3), (1, 2, 3), (2, 1, 3), (2, 2, 3), (2, 3, 3),
                    (1, 1, 5), (3, 1, 5)]:
        raw = Counter()
        for x in product((0, 1), repeat=m*l):
            r = tuple(sum(x[i*l:(i+1)*l]) for i in range(m))
            c = tuple(sum(x[j::l]) for j in range(l))
            raw[r, c] += 1
        for r in product(range(l+1), repeat=m):
            for c in product(range(m+1), repeat=l):
                if sum(r) != sum(c):
                    continue
                b = raw[r, c]
                assert tables(r, tuple(sorted(c))) == b
                s = query(r, c, p)
                count = tournaments(s)
                reg = tournaments(((l-1)//2,)*l)
                assert (count - b*reg*2**(l*((p-1)//2))) % p == 0
                if l in (p, 1):
                    assert (count - b*2**((p*l-1)//2)) % p == 0
    for n, p in [(3, 3), (5, 5), (7, 7), (9, 3), (11, 11), (13, 13)]:
        assert (tournaments((n//2,)*n)-2**(n//2)) % p == 0


def check_padding():
    for m, n, p in [(0, 0, 3), (0, 2, 3), (1, 2, 3), (2, 1, 3),
                    (2, 2, 3), (2, 3, 5), (3, 2, 5), (3, 3, 5)]:
        for r in product(range(n+1), repeat=m):
            for c in product(range(m+1), repeat=n):
                if sum(r) != sum(c):
                    continue
                count = tables(r, tuple(sorted(c)))
                for k in (1, 2, 3):
                    l = p**k
                    b = (l-n)//2
                    z = l-n-b
                    rp = tuple(a+b for a in r)
                    cp = c + (m,)*b + (0,)*z
                    s = query(rp, cp, p)
                    order = m+p*l
                    assert len(s) == order
                    assert sum(s) == comb(order, 2)
                    assert max(abs(2*t+1-order) for t in s) <= 4*p*p
                    if l <= 9:
                        assert tables(rp, tuple(sorted(cp))) == count
                    if order <= 12:
                        assert (tournaments(s)-count*2**((p*l-1)//2)) % p == 0
                    if k < 3:
                        continue
                    assert 8*p*p < order
                    t = 0
                    for i, a in enumerate(s[:-1], 1):
                        t += a
                        assert t > comb(i, 2)
                    forced = Counter({(p*l-1)//2: b*p})
                    forced[(p*l-1)//2+m] += b*p
                    remaining = Counter(s)
                    remaining.subtract(forced)
                    assert min(remaining.values()) >= 0
                    assert remaining.total() == m+p*n+p*(z-b) < p*p+2*p
    assert tables((2, 0), (0, 2)) == 0


def primes(limit):
    sieve = bytearray([1])*(limit+1)
    sieve[:2] = bytes(2)
    for i in range(2, limit+1):
        if sieve[i]:
            yield i
            for j in range(i*i, limit+1, i):
                sieve[j] = 0


def check_supply():
    assert tuple(primes(19)) == (2, 3, 5, 7, 11, 13, 17, 19)
    for a, t in product(range(9), repeat=2):
        ps = [p for p in primes(32*(a+t+2)**2) if p > a]
        assert len(ps) > t
        assert prod(ps) > 2**t


def check_decoder():
    """Test the decoder on synthetic answers having the required residues."""
    for r, c in [((1,), (1,)), ((2, 0), (0, 2)), ((1, 1), (1, 1)),
                 ((2, 1), (1, 1, 1)), ((2, 2, 2), (2, 2, 2))]:
        m, n = len(r), len(c)
        count = tables(r, tuple(sorted(c)))
        a = m+n+2
        ps = [p for p in primes(32*(a+m*n+2)**2) if p > a]
        modulus = prod(ps)
        assert modulus > 2**(m*n)
        for k in (3, 5):
            total = 0
            for p in ps:
                factor = pow(2, (p**(k+1)-1)//2, p)
                answer = factor*count + p*(p**2+1)
                other = modulus // p
                inverse = pow(other*factor % p, p-2, p)
                assert (other*factor*inverse) % p == 1
                total += other*inverse*(answer % p)
            assert total % modulus == count


def check_alternants():
    """Multiply the signed denominator by the enumerated score polynomial."""
    for n in range(6):
        pairs = [(i, j) for i in range(n) for j in range(i)]
        coeff = Counter()
        for choices in product(*pairs):
            coeff[tuple(choices.count(i) for i in range(n))] += 1
        lhs = Counter()
        rhs = Counter()
        for exps in permutations(range(n)):
            sign = (-1)**sum(exps[i] < exps[j] for i, j in pairs)
            lhs[tuple(2*i for i in exps)] = sign
            for s, count in coeff.items():
                rhs[tuple(i+j for i, j in zip(s, exps))] += sign*count
        assert lhs == rhs
        for s, count in coeff.items():
            assert coeff[tuple(sorted(s, reverse=True))] == count


def check_replication():
    """The repeated-margin identity of Panova and of Liu and Meng."""
    for a, b, p in [((1, 1), (1, 1), 3), ((1, 1, 2), (2, 2), 3),
                    ((2, 2), (1, 1, 2), 3), ((2, 1), (1, 2), 5),
                    ((1, 1, 1), (1, 2), 3)]:
        q, h = len(a), len(b)
        value = tables(a*p, tuple(sorted(b*p)))
        assert value % p**q == 0
        assignments = sum(all(sum(a[i] for i in range(q) if choice[i] == j) == b[j]
                              for j in range(h)) for choice in product(range(h), repeat=q))
        factor = prod((p-1)*comb(p, d)//p for d in a)
        assert (value//p**q-factor*assignments) % p == 0
        assert ((-1)**sum(a)*prod(a)*value//p**q-assignments) % p == 0
        if a == (1, 1, 2):
            assert value == 707400


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_small()
    check_padding()
    check_supply()
    check_replication()
    check_decoder()
    check_alternants()
    example = query((1, 1), (0, 1, 1), 3)
    assert tournaments(example) == 14_118_032_288
    print("Example", example, tournaments(example))
    print("Tournament, table, padding, decoding, alternant and replicated margin checks passed.")
