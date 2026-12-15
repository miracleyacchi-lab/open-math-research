from tags import graph
from routing import params
from explore import fmt,find
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent/'../h3_g41'))
from markers import flow,markgate

def gate(A,B,C,full,r):
    z=params(A,B,C)
    if not z:return
    ns,Ms,Ks,*_=z;s=sum(ns);M=[Ms[0]]*ns[0]+[Ms[1]]*ns[1];K=[2*B-x for x in M]
    F=full;D=[M[h]-B-sum(K[g]-2 for g in F[h]) for h in range(s)]
    if min(D)<0:return
    S=[[h for h in range(s) if g in F[h]] for g in range(s)]
    N=[sum(M)-M[g]-sum(M[h] for h in S[g]) for g in range(s)]
    ell=[C-M[g]-sum(M[h] for h in S[g]) for g in range(s)]
    needs=[];local=[]
    for g in range(s):
        delta=max(0,K[g]*ell[g]-2*N[g])
        if not delta:
            needs.append(0);local.append(None);continue
        p=(delta+r-1)//r
        if not 1<=p<=K[g]-2:return
        d=r+2;n=(K[g]*d-p*r)//2
        if d>ell[g] or n>N[g] or n<p+r:return
        es=graph(K[g],d,p,r);f=sum(w for a,b,w in es if min(a,b)>=p)
        needs.append(p);local.append((d,p,r,n,f))
    if not sum(needs):return
    cap=[min(D[h],M[h]-r) for h in range(s)]
    if min(cap)<0 or sum(cap)<sum(needs):return
    allowed=[[g for g in range(s) if g!=h and g not in F[h] and needs[g]] for h in range(s)]
    sol=flow(cap,needs,allowed)
    if sol is None:return
    # need actual number of source label sets to fit.
    for g in range(s):
        if not needs[g]:continue
        src=sum(bool(sol[h].get(g)) for h in range(s))
        d,p,r,n,f=local[g]
        if src*r>f or p+src*r>n:return
    return M,F,ell,N,D,cap,needs,sol,local

def scan():
    from collections import Counter
    from random import Random
    from routing import route
    from tags import gate as star_tag
    rng=Random(451);co=Counter();best={}
    for _ in range(60000):
        A=2*rng.randrange(3,46);B=rng.randrange(5,65);C=rng.randrange(A+B-1,(A-1)*(B-1))
        z=params(A,B,C)
        if z is None:continue
        ns,Ms,Ks,Ds,G=z;s=sum(ns);M=[Ms[0]]*ns[0]+[Ms[1]]*ns[1];K=[2*B-x for x in M]
        if rng.random()<.5:
            w=rng.randrange(0,min(s-1,(Ms[0]-B)//max(1,Ks[0]-2))+1)
            F=[{(h+j)%s for j in range(1,w+1)} for h in range(s)]
        else:
            F=[]
            for h in range(s):
                gs=[g for g in range(s) if g!=h];rng.shuffle(gs);d=M[h]-B;fs=set()
                for g in gs:
                    if d>=K[g]-2 and rng.random()<.9:fs.add(g);d-=K[g]-2
                F.append(fs)
        for r in range(2,min(Ms[0]-1,20)+1,2):
            sol=gate(A,B,C,F,r)
            if sol is None:continue
            co['all']+=1
            if markgate(A,B,C,M,F) is not None:continue
            co['outside same F old global markers']+=1
            if find(A,B,C) or route(A,B,C) or star_tag(A,B,C):continue
            key=bool(any(F));co['outside old cyclic/new dedicated']+=1
            it=(A*B*C,A,B,C,r,sol)
            if key not in best or it[0]<best[key][0]:best[key]=it;print(key,it,flush=True)
            break
    print(co,best,flush=True)
if __name__=='__main__':scan()
