# Independent trial division and reverse adjacency, rather than sieving successors.
from fractions import Fraction as F
from math import isqrt,prod
from itertools import combinations
B=100000; A=13; E=41
def prime(n):return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
P=[p for p in range(7,B+1,6) if prime(p)]; S=set(P)
G={p:[] for p in P}
for q in P:
    x=q+1
    for d in range(2,isqrt(x)+1):
        if x%d==0:
            for p in {d,x//d}:
                if p in S and p<q and x//p%2==0:G[p].append(q)
L=[]
for p in P:
    x=p+1
    for r in (2,5):
        while x%r==0:x//=r
    if x==1:L.append(p)
T=F(0)
for h in range(1, (B+1).bit_length()+1):
    w=0
    while 2**h*5**w<=B+1:
        if (h+w)%2==1:T+=F(2,2**h*5**w)
        w+=1
S_tail=F(4,3)*F(25,24)*(1+F(1,10))-T
assert S_tail==F(271369,2304000000)
scale=F(4,3)*(1+F(1,2**A))*(1+F(1,5**E))/(1-S_tail)
large=F(B+2,B)
def ub(M,forbid=None,omit=None,roots=()):
    U={};inv={q:p for p,q in M.items()}
    for p in reversed(P):
        if p in roots:b=F(1)
        elif p in M:b=U[M[p]]
        else:b=max([large]+[U[q] for q in G[p] if (p,q)!=forbid and inv.get(q,p)==p and all(((q+1)//p)%r for r in M)])
        U[p]=F(p+1,p)*b
    return scale*prod(U[p] for p in L if p!=omit)
def up6(x):return (10**6*x.numerator+x.denominator-1)//x.denominator
assert up6(ub({}))==2005527
for p,v in zip((7,19,31,79,127,199,499),(1611719,1827881,1907220,1960736,1988620,1989886,1998396)):
    x=ub({},omit=p);assert x*large<2 and up6(x)==v
M={}
for (p,q),v in zip(((7,13),(19,37),(31,61),(79,157),(199,397),(13,103),(37,73),(157,313)),(1871997,1937741,1973877,1988455,1999913,1992127,1978371,1997802)):
    x=ub(M,forbid=(p,q));assert x*large<2 and up6(x)==v;M[p]=q
rmap={13:7,37:19,157:79}
for roots,cap in zip([r for k in range(1,4) for r in combinations(rmap,k)],(236,166,2223,86,164,127,74)):
    c=ub({rmap[q]:q for q in roots},roots=roots);assert c<2 and cap<=(2+c)/(2-c)<cap+1
print('PASS independent: 7 leaf exclusions, 8 edge exclusions, 7 root caps')
