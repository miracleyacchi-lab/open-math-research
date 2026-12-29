"""Second implementation of the D<=5 search, for r>=12. All guards abort."""
from math import isqrt
from functools import lru_cache
import sys
if not __debug__:raise SystemExit(1)
U=10**28
def v2(q):return (q&-q).bit_length()-1
def odd(q):return q>>v2(q)
def ceil(u,d):return -(-u//d)
@lru_cache(1000000)
def prime(q):
    if q<3 or q%2==0:return False
    assert q<10**14,q
    return all(q%j for j in range(3,isqrt(q)+1,2))
@lru_cache(200000)
def nextp(x):
    while not prime(x):x+=2
    return x
@lru_cache(500000)
def cost(p,e):
    if e==1:
        v=(p+1)//2
        c=ceil(U,p)+(cost(v,1) if prime(v) else 0)
        return min(ceil(3*U,2*odd(p-1)),max(c,cost(p,2)))
    E=1<<(e-1).bit_length()
    if E==2 and p<10000 and not prime((p*p+1)//2):
        E=4
    return ceil(U,p**e)+ceil(3*U,2*odd(p**E-1))
smallprimes=[p for p in range(3,300,2) if prime(p)]
@lru_cache(200000)
def supplies(t):
    return tuple(p for p in smallprimes if t%p==0)
def rec(A,B,items,starts,L,pending,min_a):
    # A/B equals one half of the assigned odd product.
    # starts paths have yet to be chosen, their minima are >= L.
    # Each pending pair means a prime base and a lower bound on its exponent.
    global n,peak,terms
    n+=1
    if A>=B:return
    charges={p:e for p,e,x in items}
    if len(charges)!=len(items) or any(q in charges for q,e in pending):return
    h=0
    missing=min((p for q,e,x in items for p in supplies(x+1) if p not in charges),default=10**80)
    if missing<10**80 and all((p if e>1 else 2*odd(p-1)+1)>missing for p,e in pending):
        if not starts or L>missing:return
    else:missing=10**80
    for q,e,x in items:
        t=x+1;h+=v2(t)
        for p in charges:
            while t%p==0:
                t//=p;charges[p]-=1
                if charges[p]<0:return
    if not pending and not starts:
        terms+=1
        if len(items)>=12 and A*((1<<(h-1))+1)==(B<<(h-1)):
            print("NEW",items,h-1,flush=True);raise ValueError()
        return
    a=max(min_a,h+starts+len(pending)-1)
    while True:
        Y=(1<<a)+1
        if A*Y>=(B<<a) or any(c==0 and Y%p==0 for p,c in charges.items()):
            a+=1
        else:break
        assert a<1000
    gap=U*((Y-1)*B-A*Y)//((Y-1)*B)
    if gap<1000 or any(ee>150 for pp,ee in pending): raise RuntimeError((items,pending,a,A,B,gap))
    tasks=[(cost(p,e),p,e) for p,e in pending]
    if not starts and sum(z[0] for z in tasks)<gap:return
    bound,p,e=max(tasks,default=(0,0,0))
    if starts and ceil(5*U,L-1)>bound:
        other=sum(z[0] for z in tasks)
        while other+starts*ceil(5*U,L-1)>=gap and ceil(5*U,L-1)>bound:
            r=nextp(L);L=r+2
            assert r<10**80
            if r>missing:return
            if r in charges or any(b==r for b,k in pending):continue
            if starts==1 and other+2*ceil(U,r-1)+cost(r,2 if prime((r+1)//2) else 1)<gap:continue
            peak=max(peak,r)
            u=r;AB=A;BB=B;xx=items
            # q is the path minimum so its exponent is >=2 or it is a nonfree end.
            lo=2 if prime((r+1)//2) else 1
            while True:
                rec(AB,BB,xx,starts-1,L,pending+[(r,lo)],a)
                u=2*u-1
                if u in charges or not prime(u):break
                xx=xx+[(u,1,u)]
                AB*=u+1;BB*=u
                if AB>=BB:break
        if other+starts*ceil(5*U,L-1)<gap:return
    assert L<10**80
    if starts and L>missing:return
    if starts and sum(z[0] for z in tasks)+starts*ceil(5*U,L-1)<gap:return
    assert p
    rest=pending.copy();rest.remove((p,e))
    rec(A,B,items,starts,L,rest+[(p,e+1)],a)
    x=p**e
    r=(x+1)//2
    if (e&(e-1))==0 and prime(r):
        if r in charges or any(b==r for b,k in rest):return
        rest.append((r,1))
    rec(A*(x+1),B*x,items+[(p,e,x)],starts,L,rest,a)
sys.setrecursionlimit(3000)
for d in range(1,6):
    n=0;peak=0;terms=0
    rec(1,2,[],d,3,[],11)
    rec(2,3,[(3,2,9),(5,1,5)],d,7,[],11)
    print(f"D={d} nodes={n} peak_admitted={peak} complete={terms} extra=0",flush=True)
