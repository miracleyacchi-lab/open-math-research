from fractions import Fraction as F
from itertools import product
from math import prod, isqrt
from functools import lru_cache
from collections import Counter
c=Counter()
def fac(n):
    f={}; q=2
    while q*q<=n:
        while n%q==0: f[q]=f.get(q,0)+1; n//=q
        q+=1
    if n>1:f[n]=1
    return f
def ds(n):return sorted(prod(p**j for p,j in zip(fac(n),v)) for v in product(*(range(k+1) for k in fac(n).values())))
def phi(n):return prod((p-1)*p**(k-1) for p,k in fac(n).items())
@lru_cache(None)
def packet(x,d):
    y=x**d+1
    for z in ds(d)[:-1]:y,r=divmod(y,packet(x,z));assert not r
    return y
def val(n,p):
    k=0
    while n%p==0:n//=p;k+=1
    return k,n
for r in range(1,5):
  for ks in product(range(1,6),repeat=r):
    A=prod(F(k+2,2) for k in ks)
    W=[F(0)]*r;lost=W.copy()
    for v in product(*(range(k+1) for k in ks)):
      s=sum(j>0 for j in v);w=F(1,2**s)
      for i,j in enumerate(v):
        W[i]+=j*w
        if max(v)<=1 and s%2==0:lost[i]+=j*w
    for i,k in enumerate(ks):
      assert W[i]==F(k*(k+1),4)*prod(F(l+2,2) for j,l in enumerate(ks) if j!=i)
      assert lost[i]==(F(3,2)**(r-1)-F(1,2)**(r-1))/4
      assert 2*lost[i]<=W[i] and W[i]>=A*k/3
      c['weight_coordinates']+=1
for t in range(1,13):
  for R in range(1,102,2):
    if any(k>1 for k in fac(R).values()):continue
    Q=packet(2**t,R);k,res=val(Q,5)
    assert (res==1)==(R==1 and t==2)
    if R>1:assert k==int(R==5 and t%4==2)
    f=F(Q,2**(t*phi(R)));assert F(1,2)<f<2
    c['binary_cores']+=1
    ri=1;qs=list(fac(R))
    for i,q in enumerate(qs):
      g=F(packet(2**t,ri),2**(t*phi(ri)))
      eps=(-1)**(len(qs)-i)
      assert abs(f/g**eps-1)<16*F(1,2**(t*q))
      c['binary_prefixes']+=1;ri*=q
for d in range(3,10000,2):
    f=fac(d);R=prod(f)
    if R!=d:
        assert min(f)<=d//R;c['nonsquarefree_first_step']+=1
# Synthetic unpaid sets compatible with the at-most-one nonbase-unpaid rule;
# not a claim that these are actual UPNs.
for a in range(3,10000,2):
    D=ds(a)[1:]
    for unpaid in [None,*D]:
        paid=[d for d in D if d!=unpaid]
        if not paid:continue
        assert max(paid)**2>=a;c['localization_profiles']+=1
# Known sole-five balance controls (e=1 is allowed for the wider equation).
for n in (60,87360,146361946186458562560000):
    f=fac(n);assert prod(p**k+1 for p,k in f.items())==2*n
    a=f[2];b=a&-a;ordinary=set(f)-{2,5};X=0;seen=set()
    for d in ds(a//b):
        Q=packet(2**b,d);P=set();todo=list(ordinary&set(fac(Q)))
        while todo:
            p=todo.pop();assert p not in P and p not in seen;P.add(p);todo+=list(ordinary&set(fac(p+1)))
        seen|=P;M=F(Q)*prod(F(p+1,p) for p in P)/2**sum(val(p+1,2)[0] for p in P)
        assert M.denominator==1
        w,res=val(M.numerator,5);assert res==1;X+=w
        if w:
            # Verify with a rigorous integer lower bound on log2 M, avoiding floats.
            D=2**len(P)*(len(P)+M.numerator.bit_length()-1+8)
            assert b*d<=D**(2**len(fac(d)));c['actual_paid_packets']+=1
    assert X>0;c['known_sole_five']+=1
print(dict(sorted(c.items())))
