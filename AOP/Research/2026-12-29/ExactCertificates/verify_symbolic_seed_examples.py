#!/usr/bin/env python3
"""Proof-directed finite tests for subspace-partition and Fourier bridge constructions.
No execution of Lean: python3 verify_symbolic_seed_examples.py
"""
from itertools import product
from math import prod
from verify_certificates import matrix, require

def add(xs):
    out=0
    for x in xs:
        out ^= x
    return out

def binary_mixed_partition():
    U = [list(range(4))] + [[0,x] for x in range(4,8)]
    require(sorted(x for u in U for x in u if x) == list(range(1,8)), "not a partition")
    require(all(a^b in u for u in U for a in u for b in u), "not additive subgroups")
    X = list(product(*U))
    centers = [x for x in X if add(x) == 0]
    seen = set()
    for c in centers:
        ball = {c[:i]+(x,)+c[i+1:] for i,u in enumerate(U) for x in u}
        require(not seen&ball and len(ball)==8, "intersecting or wrongly sized balls")
        seen |= ball
    require(seen == set(X) and len(centers)==8, "coverage/count failed")
    dims = list(map(len,U))
    print(f"mixed perfect leaf: dims={dims}; full owner count {len(centers)}; disjoint 0/1 tangent basis {len(seen)}")

def syndrome(word, cols):
    return add(c for i,c in enumerate(cols) if (word>>i)&1)

def rows_of_check(cols,m):
    return [sum(((c>>j)&1)<<i for i,c in enumerate(cols)) for j in range(m)]

def test_fourier(m):
    h = 1
    H = [v for v in range(1,1<<m) if v!=h]
    L = H.copy()
    i,j = H.index(2),H.index(3) # pair u and u+h
    L[i],L[j] = L[j],L[i]
    k = len(H)
    G = range(1<<k)
    H_rows = rows_of_check(H,m)
    rowspace = {syndrome(mask,H_rows) for mask in range(1<<m)}
    require(len(rowspace)==1<<m and all(syndrome(b,L)==0 for b in rowspace), "LH^T != 0")
    canon = lambda x: min(x^b for b in rowspace)
    Q = {canon(x) for x in G}
    C = [x for x in G if syndrome(x,H)==0]
    missing = {x for x in G if syndrome(x,H)==h}
    covered = set()
    for c in C:
        ball={c}|{c^(1<<j) for j in range(k)}
        require(not covered&ball,"balls overlap")
        covered |= ball
    require(covered == set(G)-missing and len(C)==len(Q)==len(missing), "expected one missing affine code coset")
    F={canon(0)}|{canon(1<<j) for j in range(k)}
    require(len(F)==k+1 and {syndrome(x,L) for x in F} == set(range(1<<m))-{h}, "bad character features")
    B=[x for x in Q if syndrome(x,L)==0]
    freq=set()
    for a in B:
        block={canon(a^f) for f in F}
        require(not freq&block,"overlapping dense owner features")
        freq |= block
    remain={x for x in Q if syndrome(x,L)==h}
    require(freq|remain==Q and not freq&remain and len(B)==len(C)//(1<<m), "Fourier group coverage/count failed")
    witness_R = len(covered)+len(freq)
    print(f"shortened binary m={m}, k={k}: ambient {len(G)}, coordinate centers {len(C)}, sign owners {len(B)}, rank {witness_R}, remaining {len(remain)}")
    if m==3:
        # Independent physical matrix check over GF(101): signs here only, no mode quotient.
        def point(x,sign):
            return [[1,(-1 if (x>>j)&1 else 1)] if sign
                    else ([0,1] if (x>>j)&1 else [1,0]) for j in range(k)]
        physical=[point(x,False) for x in C]+[point(x,True) for x in B]
        floor_rank=mod_rank(matrix([2]*k,physical,[[] for _ in range(k)]),101)
        a=next(iter(remain))
        ceil_rank=mod_rank(matrix([2]*k,physical+[point(a,True)],[[] for _ in range(k)]),101)
        require((floor_rank,ceil_rank)==(63,64),"physical ranks differ from Fourier prediction")
        print(f"independent literal integer Jacobian mod 101: floor rank {floor_rank}, ceiling rank {ceil_rank}")

def mod_rank(A,p):
    B=[[x%p for x in r] for r in A]
    r=0
    for j in range(len(B[0])):
        i=next((i for i in range(r,len(B)) if B[i][j]),None)
        if i is None:
            continue
        B[r],B[i]=B[i],B[r]
        inv=pow(B[r][j],-1,p)
        B[r]=[(x*inv)%p for x in B[r]]
        for i in range(r+1,len(B)):
            f=B[i][j]
            if f:
                B[i]=[(x-f*y)%p for x,y in zip(B[i],B[r])]
        r+=1
        if r==len(B):
            break
    return r

if __name__=="__main__":
    binary_mixed_partition()
    test_fourier(3)
    test_fourier(4)
