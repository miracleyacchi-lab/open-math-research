from pathlib import Path
import sys
base=Path(__file__).resolve().parent
sys.path[:0]=[str(base/'../h3_g39'),str(base/'../h3_g41')]
from markers import flow
from random import Random
from collections import Counter

def candidate(A,B,C,M0):
    assert A%2==1
    L=A+B-2;s=A//2;R=(A*B*C+L+C-1)//(L+C);m,q=divmod(R-M0,s)
    if not(B>=5 and L<C<(A-1)*(B-1) and 0<=M0<=B and m>=B and 2*B-m>=3 and B>=2*(2*B-m)-1):return
    z=[(h+1)*q//s-h*q//s for h in range(s)]
    M=[m+u for u in z];K=[2*B-x for x in M];Kmin=min(K);K0=B-M0
    for w in sorted({max(0,min(s-1,(m-B)//(max(K)-2)-d)) for d in [-1,0,1]},reverse=True):
        F=[{(h+j)%s for j in range(1,w+1)} for h in range(s)]
        D=[M[h]-B-sum(K[g]-2 for g in F[h]) for h in range(s)]
        if min(D)<0:continue
        # cheapest allocation to singleton: first use high-pair donors with plenty surplus
        G0=[];spent=0
        if K0>1:
            need=max(0,K0*(C-M0)-(R-M0))
            for h in sorted(range(s),key=lambda h:(D[h],M[h]),reverse=True):
                if (K0-1)*spent>=need:break
                if D[h]>=K0-1:
                    D[h]-=K0-1;G0.append(h);spent+=M[h]
            if (K0-1)*spent<need:continue
        S=[[h for h in range(s) if g in F[h]] for g in range(s)]
        ell=[C-M[g]-sum(M[h] for h in S[g]) for g in range(s)]
        N=[R-M[g]-sum(M[h] for h in S[g]) for g in range(s)]
        de=[max(0,K[g]*ell[g]-2*N[g]) for g in range(s)]
        if not any(de):return M,F,G0,[{} for h in M],ell
        for lim in sorted({1,2,3,4,max(1,max(D)),max(1,max(D)//2)}):
            cap=[min(d,lim,max(0,M[h]-1)) for h,d in enumerate(D)]
            if not sum(cap):continue
            for gain in sorted({m-1,m-max(cap),m-max(cap)//2},reverse=True):
                if gain<=0:continue
                req=[(de[g]+min(gain,max(1,ell[g]-1))-1)//min(gain,max(1,ell[g]-1)) for g in range(s)]
                if any(req[g]>K[g]-2 or (req[g] and ell[g]<=1) for g in range(s)) or sum(req)>sum(cap):continue
                allow=[[g for g in range(s) if req[g] and h!=g and g not in F[h]] for h in range(s)]
                T=flow(cap,req,allow)
                if not T:continue
                if all(de[g]<=sum(ts.get(g,0)*min(M[h]-sum(ts.values()),max(0,ell[g]-1)) for h,ts in enumerate(T)) for g in range(s)):
                    return M,F,G0,T,ell

def scan():
    rng=Random(4707);co=Counter();best={}
    for j in range(28000):
        A=2*rng.randrange(3,34)+1;B=2*rng.randrange(2,34)+1
        C=rng.randrange(A+B-1,(A-1)*(B-1))
        L=A+B-2;R=(A*B*C+L+C-1)//(L+C);m=2*R//A
        for M0 in sorted({B,B-1,*range(max(1,m//2-2),min(B,m//2+5)+1)}):
            t=candidate(A,B,C,M0)
            if t:
                co['passing']+=1;co['singleton full nonempty']+=bool(t[2]);co['tag nonempty']+=any(t[3])
                key=(bool(t[2]),M0==B)
                item=(A*B*C,A,B,C,M0,t)
                if key not in best or best[key][0]>item[0]:best[key]=item;print('best',key,item,flush=True)
                break
    print(co,best,flush=True)
if __name__=='__main__':scan()
