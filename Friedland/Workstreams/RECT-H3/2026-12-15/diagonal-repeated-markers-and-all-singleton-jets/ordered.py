from pathlib import Path
import sys
base=Path(__file__).resolve().parent
sys.path[:0]=[str(base/'../h3_g39'),str(base/'../h3_g41'),str(base/'../h3_g47')]
from explore import fmt,find
from markers import flow
from random import Random
from collections import Counter
from hall import exact

def target_status(B,C,M,F,T,g,cleared,scalar_only=True):
    S=[h for h in range(len(M)) if g in F[h]];N=sum(M)-M[g]-sum(M[h] for h in S);ell=C-M[g]-sum(M[h] for h in S)
    if ell<=0:return True
    K=2*B-M[g]
    if N<ell:return False
    hs=[h for h,ts in enumerate(T) if ts.get(g,0)]
    groups=[h for h in hs for j in range(T[h][g])]
    U={h:min(ell-1,M[h]-sum(num for k,num in T[h].items() if k not in cleared)) for h in hs}
    if len(groups)>K:return False
    if len(groups)<=K-2:return K*ell-2*N<=sum(U[h] for h in groups)
    return not scalar_only and exact(K,ell,N,groups,U)

def order(B,C,M,F,T,unordered=False,scalar_only=True):
    for h,ts in enumerate(T):
        assert M[h]-B-sum(2*B-M[g]-2 for g in F[h])>=sum(ts.values())
        assert all(h!=g and g not in F[h] for g in ts)
    done=set();layers=[]
    while len(done)<len(M):
        now=[g for g in range(len(M)) if g not in done and target_status(B,C,M,F,T,g,set() if unordered else done,scalar_only)]
        if not now:return
        done.update(now);layers.append(now)
    return layers

def choose(A,B,C,force=False):
    L,s,R,m,q,*_=fmt(A,B,C)
    if not(0<q<s and m>=B and 2*B-m>=3):return
    z=[(h+1)*q//s-h*q//s for h in range(s)]
    M=[m+u for u in z];K=[2*B-x for x in M];K0=max(K)
    for w in sorted({max(0,min(s-1,(m-B)//(K0-2)-d)) for d in [-1,0,1,2]}):
        F=[{(h+j)%s for j in range(1,w+1)} for h in range(s)]
        D=[M[h]-B-sum(K[g]-2 for g in F[h]) for h in range(s)]
        if min(D)<0:continue
        S=[[h for h in range(s) if g in F[h]] for g in range(s)]
        ell=[C-M[g]-sum(M[h] for h in S[g]) for g in range(s)]
        N=[R-M[g]-sum(M[h] for h in S[g]) for g in range(s)]
        de=[max(0,K[g]*ell[g]-2*N[g]) for g in range(s)]
        if not any(de):continue
        for limit in sorted({1,2,3,4,max(1,max(D)),max(1,max(D)//2)}):
            caps=[min(d,limit,max(0,M[h]-1)) for h,d in enumerate(D)]
            if not sum(caps):continue
            for gain in sorted({m-1,m-max(caps),m-max(caps)//2,m-max(1,max(caps)//3)}):
                if gain<=0:continue
                req=[(de[g]+min(gain,max(1,ell[g]-1))-1)//min(gain,max(1,ell[g]-1)) for g in range(s)]
                if any(req[g]>K[g]-2 or (req[g] and ell[g]<=1) for g in range(s)):continue
                if sum(req)>sum(caps):continue
                allow=[[g for g in range(s) if req[g] and h!=g and g not in F[h]] for h in range(s)]
                T=flow(caps,req,allow)
                if T is None:continue
                o=order(B,C,M,F,T)
                if o:
                    old=order(B,C,M,F,T,True)
                    yield (M,F,T,o,bool(old))

def test():
    rng=Random(4806);count=Counter();best={};ordered_example=None
    for j in range(55000):
        A=2*rng.randrange(3,42);B=rng.randrange(5,72);L=A+B-2
        C=rng.randrange(L+1,(A-1)*(B-1))
        for M,F,T,o,old in choose(A,B,C) or []:
            count['passing graph']+=1
            if not old:
                count['ordered only same graph']+=1
                v=(A*B*C,A,B,C,M,F,T,o)
                if ordered_example is None or v[0]<ordered_example[0]:ordered_example=v;print('ordered-only best',repr(v),flush=True)
            if B<2*(2*B-min(M))-1:
                count['new small B']+=1
                val=(A*B*C,A,B,C,M,F,T,o,old)
                if 'smallB' not in best or val[0]<best['smallB'][0]:best['smallB']=val;print('small B best',repr(val),flush=True)
            if not find(A,B,C):
                count['outside cyclic G39']+=1
                val=(A*B*C,A,B,C,M,F,T,o,old)
                if 'gate' not in best or val[0]<best['gate'][0]:best['gate']=val;print('outside G39 best',repr(val),flush=True)
            break
    print(count,repr(best),repr(ordered_example),flush=True)
if __name__=='__main__':test()
