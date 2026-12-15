from fractions import Fraction as F
from math import gcd,lcm,isqrt,prod
from functools import lru_cache
@lru_cache(None)
def fac(n):
    f={};p=2
    while p*p<=n:
        while n%p==0:f[p]=f.get(p,0)+1;n//=p
        p=3 if p==2 else p+2
    if n>1:f[n]=f.get(n,0)+1
    return f
def order(x,r):
    assert gcd(x,r)==1
    v=x%r;k=1
    while v!=1:v=v*x%r;k+=1
    return k
wit=[(4,13,4,12),(5,313,8,156),(6,11489,16,5744),(7,2593,32,81)]
for t,r,o5,o2 in wit:
    assert fac(r)=={r:1}
    assert order(5,r)==o5 and order(2,r)==o2
    assert 2**(t-2)%o5==0
assert lcm(*(o2//(o2&-o2) for _,_,_,o2 in wit))==378027
assert order(5,9)==6 and order(5,31)==3 and order(2,31)==5 and fac(31)=={31:1}
print('order witnesses verified:',wit,'and r=31 for q=3')
for t,r,repeat in [(1,13,None),(2,241,11),(3,97,7),(4,193,7)]:
    b=2**t;Q=(2**(3*b)+1)//(2**b+1)
    assert Q%r==0 and fac(r)=={r:1}
    if t==1:assert 7 in fac(r+1) and 7%(6*b)!=1
    if t in (2,3):assert fac(r+1)[repeat]>=2
    if t==4:assert 97 in fac(r+1) and fac(97+1)[repeat]>=2
    print('q=3 residual t',t,'root',r,'Q',Q)
def closure(p):
    seen={p};todo=[p];rows={}
    while todo:
        z=todo.pop();f=fac(z+1);C=tuple(q for q in f if q not in (2,5))
        if any(f[q]>1 or q in seen for q in C):return None
        seen.update(C);todo.extend(C);rows[z]=(f[2],f.get(5,0),C)
    if prod(F(z+1,z) for z in rows)>=2:return None
    return rows
trees=cuts=complete=forced=0
for p in range(3,10001,2):
    if p==5 or fac(p)!={p:1}:continue
    R=closure(p)
    if R is None:continue
    trees+=1;ds=[1]
    for q,j in fac((p-1)//2).items():ds=[v*q**k for v in ds for k in range(j+1)]
    for M in ds:
        if M<2:continue
        todo=[p];G=set();marked=[];hasexit=False;bad={}
        while todo:
            z=todo.pop();G.add(z);h,w,C=R[z]
            inside=[s for s in C if s%(2*M)==1]
            outside=[s for s in C if s%(2*M)!=1]
            todo.extend(inside)
            U=prod(outside);B=2**(h-1)*5**w*U
            marked.append(B-1);hasexit|=bool(outside)
            if M%2==0 and M%5:
                L=order(5,M)
                if not outside:assert pow(5,w,M)==1 and w%L==0
                for r in (13,31,313,11489,2593):
                    if L%order(5,r)==0:
                        if not outside:assert (B-1)%r==0
                        if (B-1)%r:bad[r]=True
        cuts+=1;g=gcd(*marked)
        assert g==gcd(*((z-1)//2 for z in G)) and (p-1)%(2*g)==0 and g%M==0
        assert hasexit==(G!=set(R))
        for N in (2*M,3*M,5*M,g):
            if N%M:continue
            T=set();todo=[p] if p%(2*N)==1 else []
            while todo:
                z=todo.pop();T.add(z);todo.extend(s for s in R[z][2] if s%(2*N)==1)
            assert (T==G)==(g%N==0)
        if M%2==0:
            if M%5==0:assert hasexit
            else:
                L=order(5,M)
                for r in (13,31,313,11489,2593):
                    if L%order(5,r)==0 and (p-1)%r:
                        assert hasexit and bad.get(r,False);forced+=1
                if not hasexit:
                    complete+=1
                    assert all(h==1 for h,w,C in R.values())
                    assert all(w>0 and w%L==0 for h,w,C in R.values() if not C)
                    FF=prod(F(z+1,z) for z in R)
                    assert FF-1<4*F(1,5**L)
                    assert (p-1)%(5**L-1)==0
print('source-blind trees',trees,'cuts',cuts,'complete even cuts',complete,'forced witness instances',forced)
# q-adic difference of source quotients, restricted to ordinary prime-power layers
def vp(n,q):
    j=0
    while n%q==0:n//=q;j+=1
    return j
num=0
for beta in (2,5):
    for b in (2,4,8):
        for q in (3,7,11,13,17,19,23):
            for j in (1,2):
                M=b*q**j;m=M//q
                if pow(beta,m,q)==q-1:continue
                Q=(beta**M+1)//(beta**m+1)
                assert vp(Q-1,q)==j-1+vp(beta**(q-1)-1,q)
                num+=1
print('prime-power q-adic exact identities',num)
print('PASS all exact arithmetic controls; source-blind trees are not UPNs')
