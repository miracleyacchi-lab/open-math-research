"""Exact regression controls for the packet-limit and odd-divisibility arguments.
No finite regression is asserted to prove the infinite-limit theorem.
"""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
import json

def factor(n):
    out={};p=2
    while p*p<=n:
        while n%p==0:
            out[p]=out.get(p,0)+1;n//=p
        p+=1 if p==2 else 2
    if n>1:out[n]=1
    return out

def divs(n):
    a=[1]
    for p,e in factor(n).items():a=[v*p**j for v in a for j in range(e+1)]
    return sorted(a)

def phi(n):
    for p in factor(n): n=n//p*(p-1)
    return n

def mobius(n):
    f=factor(n)
    return 0 if max(f.values(),default=1)>1 else (-1)**len(f)

@lru_cache(None)
def qpacket(b,d):
    den=1
    for f in divs(d)[:-1]:den*=qpacket(b,f)
    x,r=divmod((1<<(b*d))+1,den);assert r==0
    return x

def norm(b,d):return F(qpacket(b,d),1<<(b*phi(d)))

def mob_norm(b,d):
    f=factor(d);rad=1
    for p in f:rad*=p
    M=b*d//rad;out=F(1)
    for j in divs(rad):out*=F((1<<(M*j))+1,1<<(M*j))**mobius(rad//j)
    return out

checks={}
ct=0
for b in (1,2,4,8):
 for d in range(1,100,2):
    r=norm(b,d);assert r==mob_norm(b,d)
    assert F(1,2)<r<2
    if d>1 and mobius(__import__('math').prod(factor(d)))==1:
        M=b*d//__import__('math').prod(factor(d));assert 1<r<1+F(1,1<<M)
    ct+=1
checks['cyclotomic_exact']=ct
ct=0
for b,d0,large in product((1,2,4,8),(1,3,5,9,15),((7,),(11,),(7,11),(11,13))):
    d=d0*__import__('math').prod(large)
    assert __import__('math').gcd(d0,__import__('math').prod(large))==1
    rad0=__import__('math').prod(factor(d0));M=b*d0//rad0
    y=F(1,1<<M);S=y**min(large)/(1-y)
    lim=norm(b,d0)**((-1)**len(large));v=norm(b,d)/lim
    assert 1-S<=v<=1/(1-S)
    ct+=1
checks['escaping_radical_exact_intervals']=ct
ct=0
for b,d in product((2,4,8,16),(1,3,9,25,27,49,75,147)):
    rad=__import__('math').prod(factor(d));y=F(1,1<<(b*d//rad));S=y/(1-y)
    r=norm(b,d);assert 1-S<=r<=1/(1-S);ct+=1
checks['growing_M_exact_intervals']=ct
# For small sources check the exact order theorem when the ordinary factors
# in the full source are squarefree. No claim of H2 solutions here.
ct=0
for a in range(1,27):
    b=a&-a;u=a//b;f=factor((1<<a)+1)
    if any(m>1 for p,m in f.items() if p!=5):continue
    for d in divs(u):
        for p in factor(qpacket(b,d)):
            if p==5:continue
            order=next(k for k in divs(p-1) if pow(2,k,p)==1)
            assert order==2*b*d;ct+=1
checks['squarefree_source_root_orders']=ct
# Check parity of allowable pure prime-power packets under prior necessary rules.
# b=1: all new prime powers charged; b=2: j>=2 needs M=1 mod3;
# b>=8: j=1 charged and previous forced-edge modular rules.
def allowed(k,q,j):
    if k==0:return False
    if k==1:
        if j==1:return q==3 # previously verified pure gap
        return q!=5 and 2*pow(q,j-1,3)%3==1
    if j==1:return False
    M3=pow(2,k,3)*pow(q,j-1,3)%3
    M5=pow(2,k,5)*pow(q,j-1,5)%5
    return M3!=2 and M5 not in (1,4)
ct=0
for k,q,j in product((0,1,*range(3,81)),(3,5,7,11,13,17,19,23,29,31,37,41),range(2,21)):
    assert not(allowed(k,q,j) and allowed(k,q,j+1));ct+=1
checks['no_adjacent_pure_power_regression']=ct
for M in range(1,513):
    y=F(1,1<<M);assert (1+y)>(1+y**3)**2
checks['proper_divisor_ratio_controls']=512
# Combinatorial check of the divisibility proof on small odd integers. For a1>=48,
# u1=1 is allowed only for high b; no exact solution or primality of packets assumed.
ct=surv=0
for k in (0,1,3,4,5,20,24,33):
 for u2 in range(3,400,2):
    f2=factor(u2)
    for u1 in divs(u2)[:-1]:
        if k<=1 and u1==1:continue
        f1=factor(u1);ct+=1
        if any(not allowed(k,q,j) for q,m in f2.items() for j in range(f1.get(q,0)+1,m+1)):continue
        # The first new q-power with M<a1 contradicts the exact ratio
        # budget: a1/M is an odd integer >=3.
        if any(u1 != q**f1.get(q,0) for q,m in f2.items() if m>f1.get(q,0)):continue
        if len(f2)>=2:continue
        q=next(iter(f2));assert u2==q*u1 and u1>1 and set(f1)=={q};surv+=1
checks['odd_divisibility_combinatorial_controls']=ct
checks['relaxed_pairs_satisfying_necessary_rules']=surv
print(json.dumps({'status':'EXACT_PACKET_LIMIT_CONTROLS_PASSED','scope':'arithmetic regression only; infinite limit proofs are in README; no H2 proof or Lean check',**checks},indent=2))
