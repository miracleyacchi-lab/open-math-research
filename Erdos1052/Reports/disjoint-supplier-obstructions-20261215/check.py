#!/usr/bin/env python3
from fractions import Fraction
from math import isqrt, prod
from itertools import combinations
A=(246241,123121,61561,30781,15391)
B=(279073,139537)
C=(9967,89,3)
H=[set(A)|{13},set(A)|{37},set(B)|{7,13},set(B)|{9967,7},set(B)|set(C)]
P=(3,7,11,13,19,37,79,109,157,313)
def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def v(p,x):
    k=0
    while x%p==0:k+=1;x//=p
    return k
assert all(prime(p) for p in set.union(*H)|set(P)|{5,41})
assert 2**54+1==5*13*37*109*A[0]*B[0]
assert all(p+1==2*q for p,q in zip(A,A[1:]))
assert A[-1]+1==32*13*37
assert B[0]+1==2*B[1] and B[1]+1==2*7*9967
assert 9967+1==16*7*89 and 89+1==2*3**2*5
assert 13+1==2*7
U=sorted(set.union(*H))
assert not any(all(p in h for h in H) for p in U)
pairs={frozenset(t) for t in combinations(U,2) if all(set(t)&h for h in H)}
assert pairs=={frozenset((p,q)) for p in A for q in B}
assert 2**18+1==5*13*37*109 and 5**4+1==2*313
assert 2**10+1==25*41 and 41+1==2*3*7
assert 109+1==2*5*11 and 11+1==4*3
assert 37+1==2*19 and 19+1==4*5
assert 313+1==2*157 and 157+1==2*79 and 79+1==16*5
assert sum(v(2,p+1) for p in P)==18
assert sum(v(5,p+1) for p in P)==3
F=prod(Fraction(p+1,p) for p in P)
assert F==Fraction(32768000,16410277)
assert F*(1+Fraction(1,2**18))*(1+Fraction(1,5**4))==2
assert Fraction(1,max(A))+Fraction(1,max(B))>Fraction(7,1000000)
print('prime certificates',len(set.union(*H)|set(P)|{5,41}))
print('minimum hitting sets',len(pairs),'all A x B')
print('core v2=18 v5=3 abundance',F)
print('PASS')
