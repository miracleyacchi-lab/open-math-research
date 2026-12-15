"""All-singleton first-axis construction; one ordinary row per exterior label."""
from pathlib import Path
import sys
base=Path(__file__).resolve().parent
sys.path[:0]=[str(base/'../h3_g39'),str(base/'../h3_g41'),str(base/'../h3_g47')]
from markers import flow
from collections import Counter
from random import Random
def test(A,B,C,M,F,T,ordered=True):
    R=sum(M);K=[B-x for x in M]
    for h in range(A):
        assert sum(K[g]-1 for g in F[h])+sum(T[h].values())<=M[h]-1
        assert all(h!=g and g not in F[h] for g in T[h])
    S=[[h for h in range(A) if g in F[h]] for g in range(A)]
    ell=[C-M[g]-sum(M[h] for h in S[g]) for g in range(A)]
    N=[R-C+l for l in ell]
    done=set();layers=[]
    while len(done)<A:
        now=[]
        for g in range(A):
            if g in done:continue
            if ell[g]<=0:now.append(g);continue
            p=sum(ts.get(g,0) for ts in T)
            if p>K[g]-1:continue
            G=sum(ts.get(g,0)*min(ell[g]-1,M[h]-sum(n for e,n in ts.items() if (not ordered or e not in done))) for h,ts in enumerate(T))
            if K[g]*ell[g]-N[g]<=G:now.append(g)
        if not now:return
        done.update(now);layers.append(now)
    return layers

def choose(A,B,C):
    R=(A*B*C+A+B+C-3)//(A+B+C-2);m,q=divmod(R,A)
    if not(1<=m and m+bool(q)<=B-1):return
    M=[m+(i+1)*q//A-i*q//A for i in range(A)];K=[B-x for x in M];D=[x-1 for x in M]
    for w in sorted({max(0,min(A-1,(m-1)//max(1,max(K)-1)-d)) for d in (-1,0,1,2)}):
        F=[{(h+j)%A for j in range(1,w+1)} for h in range(A)]
        D=[M[h]-1-sum(K[g]-1 for g in F[h]) for h in range(A)]
        if min(D)<0:continue
        S=[[h for h in range(A) if g in F[h]] for g in range(A)]
        ell=[C-M[g]-sum(M[h] for h in S[g]) for g in range(A)]
        N=[R-C+l for l in ell]
        de=[max(0,K[g]*ell[g]-N[g]) if ell[g]>0 else 0 for g in range(A)]
        if not any(de):return M,F,[{} for h in M],[list(range(A))]
        for lim in sorted({1,2,3,4,max(1,max(D)),max(1,max(D)//2)}):
            caps=[min(d,lim) for d in D]
            for gain in sorted({m-1,m-max(caps),m-max(caps)//2}):
                if gain<=0:continue
                req=[(de[g]+min(gain,max(1,ell[g]-1))-1)//min(gain,max(1,ell[g]-1)) for g in range(A)]
                if any(req[g]>K[g]-1 or req[g] and ell[g]<=1 for g in range(A)) or sum(req)>sum(caps):continue
                allow=[[g for g in range(A) if g!=h and g not in F[h] and req[g]] for h in range(A)]
                T=flow(caps,req,allow)
                if T is None:continue
                o=test(A,B,C,M,F,T)
                if o:return M,F,T,o
def scan():
    rng=Random(4805);co=Counter();best={}
    for _ in range(24000):
        A=rng.randrange(5,42);B=rng.randrange(5,61);C=rng.randrange(A+B-1,(A-1)*(B-1))
        if A==B:continue
        for a,b in [(A,B),(B,A)]:
            ans=choose(a,b,C)
            if ans:
                M,F,T,o=ans;co['pass']+=1;co['odd odd']+=bool(A%2 and B%2);co['tagged']+=any(T);co['order-only']+=not test(a,b,C,M,F,T,False)
                key=(bool(A%2 and B%2),bool(any(T)))
                item=(A*B*C,a,b,C,ans)
                if key not in best or item[0]<best[key][0]:best[key]=item;print('best',key,item,flush=True)
                break
    print(co,best,flush=True)
if __name__=='__main__':scan()
