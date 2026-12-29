"""Rational label-only estimators and finite checks for the dyadic variance proof."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import factorial, log, prod
from random import Random, SystemRandom
from statistics import median


def bits(q):
    """Smallest integer a with 2**a times q at least one."""
    if not 0 < q <= 1:
        raise ValueError("expected a positive probability")
    u, v = q.numerator, q.denominator
    a = v.bit_length() - u.bit_length()
    return a + int((u << a) < v)


def likelihood(word, model):
    """Probability of a label word from (stationary law, transitions, labels)."""
    pi, P, labels = model
    if not word:
        return F(1)
    w = [p * (label == word[0]) for p, label in zip(pi, labels, strict=True)]
    for symbol in word[1:]:
        w = [sum(w[i]*P[i][j] for i in range(len(w))) if label == symbol else F(0)
             for j, label in enumerate(labels)]
    return sum(w)


def add_one(counts):
    k = len(counts)
    return F(factorial(k-1)*prod(factorial(t) for t in counts),
             factorial(sum(counts)+k-1))


def hidden_code(word, states):
    """Average over binary labelings and add-one transition assignments."""
    if not word:
        return F(1)
    S = states
    total = F(0)
    for labels in product((0, 1), repeat=S):
        paths = Counter((j, (0,)*(S*S)) for j in range(S) if labels[j] == word[0])
        for symbol in word[1:]:
            step = Counter()
            for (i, counts), number in paths.items():
                for j in range(S):
                    if labels[j] == symbol:
                        t = i*S + j
                        new = counts[:t] + (counts[t]+1,) + counts[t+1:]
                        step[j, new] += number
            paths = step
        for (_, counts), number in paths.items():
            total += number*prod(add_one(counts[i*S:(i+1)*S]) for i in range(S))
    return total / (S*2**S)


def block_code(word):
    """Add-one code on consecutive super-symbols plus a fair suffix."""
    n = len(word)
    m = max(1, (n.bit_length()-1)//2)
    r, rem = divmod(n, m)
    hist = Counter(tuple(word[j*m:(j+1)*m]) for j in range(r))
    k = 2**m
    return F(factorial(k-1)*prod(factorial(t) for t in hist.values()),
             factorial(k+r-1)*2**rem)


def estimate(labels, n, b, assign=block_code, rng=None):
    """Median in bits. Use at most 3*n*b labels, n per batch, b batches."""
    if n < 1 or b < 1:
        raise ValueError("batch size and count must be positive")
    rng = rng or SystemRandom()
    i, samples = 0, []
    for j in range(b):
        if i+n > len(labels):
            raise ValueError("insufficient labels")
        q = assign(labels[i:i+n])
        samples.append(min(F(1), F(bits(q), n)) if q else F(1))
        if j+1 < b:
            i += n + rng.getrandbits((n-1).bit_length())
    return median(samples)


def simulate(model, epsilon, delta, rng=None):
    """Gap-free approximation from a rational stationary model and unbiased bits."""
    if not 0 < epsilon <= 1 or not 0 < delta < F(1, 2):
        raise ValueError("invalid accuracy or confidence")
    pi, transitions, labels = model
    S = len(pi)
    rng = rng or SystemRandom()
    m = -((-8*S.bit_length()) // epsilon)
    copies = -((-8*bits(delta/4)) // (epsilon**2))
    d = bits(delta / (2*copies*m*S))

    def draw(distribution):
        r = rng.getrandbits(d)
        cumulative = F(0)
        for state, mass in enumerate(distribution):
            cumulative += mass
            if r < int(cumulative*(1 << d)):
                return state
        raise ValueError("incomplete distribution")

    lengths = 0
    for _ in range(copies):
        x = draw(pi)
        word = [labels[x]]
        for _ in range(1, m):
            x = draw(transitions[x])
            word.append(labels[x])
        lengths += min(2*m, bits(likelihood(word, model)))
    return F(lengths, copies*m)


def sample_plan(S, R, epsilon, delta, mode):
    """Conservative certificate using rational epsilon, delta and upper bounds."""
    if S < 1 or R < 1 or not 0 < epsilon <= 1 or not 0 < delta < F(1, 2):
        raise ValueError("invalid resource parameters")
    L = S.bit_length()
    n = L
    while n*epsilon**2 < (1 << 24)*(L + R):
        n *= 2
    while True:
        if mode == "model":
            penalty = 0
        elif mode == "hidden":
            penalty = L + S + S*(S-1)*n.bit_length()
        elif mode == "block":
            m = (n.bit_length()-1)//2
            penalty = (n//m)*L + (1 << m)*n.bit_length() + m
        else:
            raise ValueError("choose model, hidden or block")
        if 512*(penalty+2) <= n*epsilon:
            return n, bits(delta)
        n *= 2


def check_words(model, n, R):
    pi, P, _ = model
    S, L = len(pi), len(pi).bit_length()
    assert sum(pi) == 1 and all(sum(row) == 1 for row in P)
    assert all(sum(pi[i]*P[i][j] for i in range(S)) == pi[j] for j in range(S))
    p = lru_cache(None)(lambda w: likelihood(w, model))
    law = {w: p(w) for w in product((0, 1), repeat=n) if p(w)}
    assert sum(law.values()) == 1
    H = -sum(q*log(q) for q in law.values())
    var = sum(q*(log(q)+H)**2 for q in law.values())
    assert var <= 52**2*n*(L+R)
    for k in range(1, n):
        mom = F(0)
        for w, q in law.items():
            ab = p(w[:k])*p(w[k:])
            mom += q*max(q/ab, ab/q)
        assert mom <= S+1

    # Every circular identity holds word by word, prior to centering.
    for w, q in law.items():
        def score(i, k):
            part = tuple(w[z] for j in range(k) if (z := (i+j) % (2*n)) < n)
            return -log(p(part))
        k = L
        while k < n:
            summed = sum(score(i, k) for i in range(2*n))
            doubled = sum(score(i, 2*k) for i in range(2*n))
            jumps = sum(score(i, k)+score(i+k, k)-score(i, 2*k) for i in range(2*n))
            assert abs(2*summed-doubled-jumps) < 1e-9
            k *= 2
        assert k == n
        cuts = sum(log(q/(p(w[:i])*p(w[i:]))) for i in range(1, n))
        assert abs(sum(score(i, n) for i in range(2*n)) + n*log(q)-cuts) < 1e-9
        assert bits(q) - 1 < -log(q, 2) + 1e-12 and -log(q, 2) <= bits(q)+1e-12
    words = list(product((0, 1), repeat=n))
    assert sum(block_code(w) for w in words) == 1
    if n <= 4:
        qs = {w: hidden_code(w, S) for w in words}
        assert sum(qs.values()) == 1
        assert all(q <= S*(2**S)*(n+1)**(S*(S-1))*qs[w] for w, q in law.items())


def check():
    for eta in (F(0), F(1, 101), F(1, 2), F(1)):
        # A directed cycle with optional uniform refresh, nonunifilar for eta > 0.
        P = [[(1-eta)*int((i+1) % 3 == j) + eta/3 for j in range(3)] for i in range(3)]
        model = ([F(1, 3)]*3, P, [0, 0, 1])
        for n in (4, 8):
            check_words(model, n, 3)
    check_words(([F(1)], [[F(1)]], [1]), 4, 1)
    # Periodic hidden chain with conditionally fair fresh bits.
    states = list(product((0, 1), repeat=2))
    P = [[F(i != j, 2) for j, _ in states] for i, _ in states]
    model = ([F(1, 4)]*4, P, [x for _, x in states])
    check_words(model, 6, 1)
    assert simulate(model, F(1), F(1, 4), Random(11)) == 1
    data = (0, 1, 1, 0)*40
    assert estimate(data, 6, 5, lambda w: likelihood(w, model), Random(7)) == 1
    assert 0 <= estimate(data, 6, 5, rng=Random(7)) <= 1
    assert 0 <= estimate(data, 4, 5, lambda w: hidden_code(w, 3), Random(9)) <= 1
    for mode in ("model", "hidden", "block"):
        n, b = sample_plan(3, 4, F(1, 4), F(1, 100), mode)
        assert b == 7 and n >= 2**24*6*16
    # No-refresh lower bound on the ambiguity of an all-zero word.
    for n in (1, 7, 31, 1000):
        eta = F(1, 128*n)
        assert (1-eta)**(n-1)/4 > F(1, 5)
        h = -eta*log(eta, 2)-(1-eta)*log(1-eta, 2)
        assert h + eta < 0.25
    print("Label estimators, word probabilities, moment and window identities passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check()
