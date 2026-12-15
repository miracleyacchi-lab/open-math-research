from pathlib import Path
import sys
base=Path(__file__).resolve().parent
sys.path[:0]=[str(base/'../h3_g45'),str(base/'../h3_g43'),str(base/'../h3_g39'),str(base/'../h3_g41')]
from routing import params,route as dedicated
from explore import find
from markers import flow,markgate
from marker_route import gate as old_gate
from tags import gate as old_star
from slotgraph import layout,safe_bound
from collections import Counter
from random import Random

def gate(A,B,C,F,r):
    z=params(A,B,C)
    if not z:return
    ns,Ms,Ks,*_=z;s=sum(ns);M=[Ms[0]]*ns[0]+[Ms[1]]*ns[1];K=[2*B-x for x in M]
    D=[M[h]-B-sum(K[g]-2 for g in F[h]) for h in range(s)]
    if min(D)<0:return
    S=[[h for h in range(s) if g in F[h]] for g in range(s)]
    N=[sum(M)-M[g]-sum(M[h] for h in S[g]) for g in range(s)]
    ell=[C-M[g]-sum(M[h] for h in S[g]) for g in range(s)]
    req=[];loc=[]
    for g in range(s):
        de=max(0,K[g]*ell[g]-2*N[g])
        if not de:
            req.append(0);loc.append(None);continue
        p=(de+r-1)//r
        if p>K[g]:return
        # choose smallest local extent with adequate parity/slack; degree >=2 by default
        v=None
        for d in range(r+2,min(ell[g],r+5)+1):
            eps=(K[g]*d-p*r)%2;n=(K[g]*d-p*r+eps)//2
            if p*r-eps>=de and d<=n<=N[g] and p+r<=n:
                v=(d,p,r,n,eps);break
        if v is None:return
        req.append(p);loc.append(v)
    if not sum(req):return
    cap=[min(D[h],M[h]-r) for h in range(s)]
    if min(cap)<0 or sum(cap)<sum(req):return
    allowed=[[g for g in range(s) if g!=h and g not in F[h] and req[g]] for h in range(s)]
    sol=flow(cap,req,allowed)
    if sol is None:return
    P=[sum(x.values()) for x in sol]
    for g in range(s):
        if not req[g]:continue
        d,p,r,n,eps=loc[g]
        groups=[h for h in range(s) for _ in range(sol[h].get(g,0))]
        v=layout(B,K[g],d,[r]*p,groups,{h:M[h]-P[h] for h in groups})
        if v is None:return
        assert len(v[0])==n
    return M,F,ell,N,D,sol,loc

def scan():
    rng=Random(4606);co=Counter();best={}
    for _ in range(45000):
        A=2*rng.randrange(3,36);B=rng.randrange(5,51);C=rng.randrange(A+B-1,(A-1)*(B-1))
        z=params(A,B,C)
        if z is None:continue
        ns,Ms,Ks,*_=z;s=sum(ns);M=[Ms[0]]*ns[0]+[Ms[1]]*ns[1];K=[2*B-x for x in M]
        if rng.random()<.75:
            w=rng.randrange(0,min(s-1,(Ms[0]-B)//max(1,Ks[0]-2))+1)
            F=[{(h+j)%s for j in range(1,w+1)} for h in range(s)]
        else:
            F=[]
            for h in range(s):
                gs=[g for g in range(s) if g!=h];rng.shuffle(gs);d=M[h]-B;fs=set()
                for g in gs:
                    if d>=K[g]-2 and rng.random()<.9:fs.add(g);d-=K[g]-2
                F.append(fs)
        for r in range(1,min(Ms[0]-1,20)+1):
            sol=gate(A,B,C,F,r)
            if sol is None:continue
            co['pass']+=1
            if not any(old_gate(A,B,C,F,j) for j in range(2,min(Ms[0]-1,20)+1,2)):
                co['outside same-F G45 even r search']+=1
                if not markgate(A,B,C,M,F) and not find(A,B,C) and not dedicated(A,B,C) and not old_star(A,B,C):
                    co['outside listed prior gates']+=1
                    key=(A!=B,bool(any(F)))
                    rec=(A*B*C,A,B,C,r,sol)
                    if key not in best or rec[0]<best[key][0]:
                        best[key]=rec
                        print('best',key,rec,flush=True)
            break
    print(co,best,flush=True)
if __name__=='__main__':scan()
