"""Exact finite checks for the triangle and mixed reversal chains."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import comb, log


def fibres(n):
    # A set bit directs a pair from the smaller index to the larger.
    pairs = list(combinations(range(n), 2))
    rows = [[sum(1 << j for j,e in enumerate(pairs) if e[k] == v)
             for k in range(2)] for v in range(n)]
    out = defaultdict(list)
    for x in range(1 << len(pairs)):
        d = tuple((x & i).bit_count() + (~x & j).bit_count() for i,j in rows)
        if d == tuple(sorted(d)):
            out[d].append(x)
    return out


def moves(V, k):
    # A balanced difference of size three or four is one directed cycle.
    return {x: {y for y in V if (x ^ y).bit_count() == k} for x in V}


def form(G, f):
    return sum((f[x]-f[y])**2 for x in G for y in G[x] if x < y)


def geometry(d, V):
    C = comb(len(d),3)-sum(comb(i,2) for i in d)
    A, B = moves(V,3), moves(V,4)
    assert all(len(A[x]) == C for x in V)
    assert 2*max(map(len,B.values())) <= C*(len(d)-3)
    if C == 0:
        assert len(V) == 1
        return
    faces = set()
    for x in V:
        for y in A[x]:
            partners = {x}
            for z in A[x]-{y}:
                (w,) = (A[y] & A[z])-{x}
                partners.add(w)
                if w in B[x]:
                    assert z in B[y]
                    faces.add(tuple(sorted((x,y,z,w))))
            assert partners == A[y]
    f = {x: (x*x+71*x)%101 for x in V}
    value = 0
    diagonal = set()
    for face in faces:
        x = face[0]
        (z,) = B[x].intersection(face)
        y,w = sorted(A[x].intersection(face))
        diagonal.update([tuple(sorted((x,z))), tuple(sorted((y,w)))])
        value += form({v:A[v].intersection(face) for v in face},f)
        value -= (f[x]-f[y]+f[z]-f[w])**2
    assert 2*len(faces) == len(diagonal) == sum(map(len,B.values()))//2
    assert value == form(B,f)
    # Floating point diagnostics on positive test functions.
    f = {x:a+1 for x,a in f.items()}
    g = {x:(C*f[x]+sum(f[y] for y in A[x]))/(2*C) for x in V}
    def cost(t):
        return sum(t[x]*log(t[x]/t[y]) for x in V for y in A[x])
    def raw(t):
        return sum(a*log(a) for a in t.values())
    assert C*cost(g) <= (C-1)*cost(f)+1e-7
    assert 2*C*(raw(f)-raw(g)) <= cost(f)+1e-7


def check_path(n, V):
    pairs = list(combinations(range(n), 2))
    bits = {e:1 << i for i,e in enumerate(pairs)}
    d = n-2
    states = {}
    for mask in range(1 << d):
        path = [0]+[1+j for j in range(d) if mask >> j & 1]+[n-1]
        states[mask] = sum(bits[e] for e in zip(path,path[1:]))
    assert sorted(states.values()) == V
    B = moves(V,4)
    for mask,x in states.items():
        expected = {states[mask ^ (1 << i) ^ (1 << j)] for i,j in combinations(range(d),2)
                    if not any(mask >> k & 1 for k in range(i+1,j))}
        assert B[x] == expected
    assert max(map(len,B.values())) == comb(d,2)


def determinant(matrix):
    a = [list(map(F,row)) for row in matrix]
    value = F(1)
    for i in range(len(a)):
        j = next((k for k in range(i,len(a)) if a[k][i]),None)
        if j is None:
            return 0
        if j != i:
            value *= -1
            a[i],a[j] = a[j],a[i]
        value *= a[i][i]
        for j in range(i+1,len(a)):
            if a[j][i]:
                q = a[j][i]/a[i][i]
                a[j] = [x-q*y for x,y in zip(a[j],a[i])]
    return value


def regular_five(V):
    assert len(V) == 24
    for mixed in (False,True):
        A = moves(V,3)
        if mixed:
            B = moves(V,4)
            A = {x:A[x] | B[x] for x in V}
        assert all(len(A[x]) == 5*(1+mixed) for x in V)
        # Degree at most 24, so equality at 25 distinct points suffices.
        for z in range(25):
            det = determinant([[z-len(A[x]) if x == y else int(y in A[x])
                                for y in V] for x in V])
            if mixed:
                assert det == z*(z-12)**5*(z-10)**6*(z*z-20*z+90)**6
            else:
                assert det == z*(z-10)*(z-6)**5*(z-4)**5*(z*z-10*z+20)**6


def check_products(a, b, r):
    # a isolated triangles, b blocks with internal scores (1,1,2,2).
    d = a+2*b
    B = d+r*b
    blocks = [3 << (a+2*i) for i in range(b)]
    W = range(1 << d)
    p = [F(x == 0) for x in W]
    rates = [F(B-j.bit_count()-r*sum((j & k).bit_count() == 1 for k in blocks),
               B) for j in W]
    for t in range(13):
        exact = [sum((-1)**((x & j).bit_count()) * rates[j]**t for j in W)/len(W)
                 for x in W]
        assert formula_tv(exact) == formula_tv(p)
        assert exact == p
        if a and B >= 2:
            u = a*F(B-1,B)**t
            assert u*u*(1-formula_tv(p)) <= 4*a
            signs = [a-2*(x & ((1 << a)-1)).bit_count() for x in W]
            assert sum(p[x]*signs[x] for x in W) == u
            assert sum(p[x]*(signs[x]-u)**2 for x in W) <= a
        p = [p[x]/2+(sum(p[x ^ (1<<i)] for i in range(d))+
                        r*sum(p[x ^ k] for k in blocks))/(2*B) for x in W]


def formula_tv(p):
    return sum(abs(v-F(1,len(p))) for v in p)/2


def main():
    for n in range(1,7):
        all_scores = fibres(n)
        for d,V in all_scores.items():
            geometry(d,V)
        if n >= 3:
            d = (1,*range(1,n-1),n-2)
            check_path(n,all_scores[d])
        if n == 5:
            fibre = all_scores[1,1,2,3,3]
            assert [len(moves(fibre,4)[x]) for x in (8,258)] == [3,2]
            regular_five(all_scores[(2,)*5])
    for a,b in [(1,0),(3,0),(0,2),(2,2)]:
        for r in [0,F(1,2),1,2,3]:
            check_products(a,b,r)
    print("Fibre geometry, entropy diagnostics, spectra, products and sign bounds passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
