from fractions import Fraction as F
from math import isqrt,prod
from collections import Counter

def fac(n):
    d=2; c=Counter()
    while d*d<=n:
        while n%d==0:c[d]+=1;n//=d
        d+=1
    if n>1:c[n]+=1
    return c

def prime(n):return n>1 and not any(n%d==0 for d in range(2,isqrt(n)+1))

# Exact integer cyclotomic recursion, no modular inversions.
Q={};cnt=0;ns=0
for d in range(1,3000,2):
    Q[d]=(2**d+1)//prod(Q[z] for z in Q if d%z==0)
    assert prod(Q[z] for z in Q if d%z==0)==2**d+1
    f=fac(d);sf=all(k==1 for k in f.values())
    assert Q[d]%8==(3 if sf else 1)
    if sf and d>1:
        assert (Q[d]%5==4)==(len(f)==2 and all(q%4==3 for q in f))
        ns+=1
    cnt+=1
# Order check via successive modular powers (not Euler's criterion).
roots=0;ordinary=0
for p in range(7,5000,2):
    if not prime(p):continue
    t=1;x=2%p
    while x!=1:x=x*2%p;t+=1
    if t%4==2:
        assert p%8 in (1,3);roots+=1
        if p%3==1:
            f=fac(p+1)
            if all(q in (2,5) or q%3==1 for q in f):
                assert f[5]%2==(p%8==3)
                if p%8==3:assert p%120==19
                ordinary+=1
T=F(3072,3071);A=F(128,127)*F(16256,16255)*T
C=F(4,3)**2*F(16,15)*A
bounds=[C,C*F(42,41),F(8,5)*F(16,15)*A,F(8,5)*F(8,7)*F(112,111)*F(16,15)*A,F(8,5)*F(8,7)*F(14,13)*F(832,831)*A,F(8,5)*F(8,7)*F(14,13)*F(104,103)*F(412,411)*T]
S=F(1,10000);E=F(1025,1024)/(1-F(4,3)*S/(1-S))/(1-S*S)
def up9(x):return (10**9*x.numerator+x.denominator-1)//x.denominator
out=[up9(b*E) for b in bounds];assert all(b*E<2 for b in bounds)
for ps in [[3,5,7,13,31],[3,5,7,13,103,127]]:assert prod(F(p+1,p) for p in ps)>2
composites=[127*2**h-1 for h in range(1,8)]+[27,55,111,25,51,207,415,831,205,411,2047]
assert all(not prime(n) for n in composites)
# Refined sparse case and low-a full binary closure (ordinary all bases <10000).
C1=F(4,3)*F(5,4)*F(256,243)*A
ref=[C1*F(18,16)*E,C1*F(12,11)*E]
assert all(b<2 for b in ref)
assert max(F(8,7)*F(42,40),F(8,7)*F(14,13)*F(130,128),F(8,7)*F(14,13)*F(104,103)*F(824,822))<=F(5,4)
assert max(F(32,31)*F(124,122),F(32,31)*F(62,61)*F(488,486))<=F(256,243)
for a in range(1,10):
    pending=fac(2**a+1);seen=set();ok=True;v=0
    while pending:
        p,k=pending.popitem()
        if k!=1 or p in seen:ok=False;break
        seen.add(p);fs=fac(p+1);v+=fs.pop(2,0)
        pending.update(fs)
    assert ok==(a in (1,2,6))
    if ok:assert v==a+1
print('refined bounds x1e9',*(up9(b) for b in ref),'small a checks',9)
print('packets',cnt,'nontrivial squarefree',ns,'root residue controls',roots,'ordinary parity controls',ordinary,'composites',len(composites))
print('upper bounds x1e9',*out);print('PASS')
