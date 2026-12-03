"""Standalone exact arithmetic certificate for the B=65536 application."""
from fractions import Fraction as Q
from math import isqrt, prod
import json
B=65536

def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))

def smooth(n):
    for d in (2,5):
        while n%d==0:n//=d
    return n==1
leaves=[p for p in range(3,B+1,2) if p!=5 and smooth(p+1) and prime(p)]
k=0
while 5**(k+1)<=B+1:k+=1
G=Q(1,4*5**k)
for t in range(k+1):
    h=max(1,((B+1)//5**t).bit_length())
    G+=Q(2,2**h*5**t)
assert len(leaves)==19 and G==Q(155473,1024000000)
D=Q(4*len(leaves),B)+8*G
assert D==Q(607821,256000000)
T=Q(2*5**41,5**41+1)
threshold=T-D-Q(2,2**14)
P0=[3,7,11,13,19,37,79,109,157,313]
F=Q(prod(p+1 for p in P0),prod(P0))
assert F==Q(32768000,16410277)
assert 2**11<2/(T-F-D)<2**12
assert 5**5<6/(2-F-D)<5**6
relaxed=sorted(P0+[1249,1279]);seen=set()
for p in relaxed:
    assert prime(p)
    v=p+1
    for d in (2,5):
        while v%d==0:v//=d
    for q in relaxed:
        if v%q==0:
            assert q<p and q not in seen
            seen.add(q);v//=q
    assert v==1
Fr=Q(prod(p+1 for p in relaxed),prod(relaxed))
assert threshold<Fr<2
print(json.dumps({'status':'PASS','B':B,'leaf_count':len(leaves),'leaves':leaves,'grid':str(G),'uniform_abundance_tail':str(D),'threshold':str(threshold),'F0':str(F),'a_cap_if_F_le_F0':11,'X_cap_if_F_le_F0':5,'relaxed_F':str(Fr),'scope':'Exact arithmetic; relaxed witness is not an H2 solution.'},sort_keys=True))
