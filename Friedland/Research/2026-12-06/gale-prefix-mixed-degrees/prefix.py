"""Whole-prefix necessary-state recurrence for actual generic Gale coranks.
Imports the previous proved bounds as a dependency, not a new geometric witness.
"""
from math import gcd,lcm
from pathlib import Path
import sys
from functools import lru_cache
from collections import Counter
root=Path(__file__).resolve().parent.parent
prev=root/'gale-convex-deletion'
if not prev.exists():prev=root/'friedland_gale_convex_closure'
sys.path.insert(0,str(prev))
from scan import improve,basecap,lower,minres,valid

@lru_cache(maxsize=150000)
def cap(u,v,d,L,K):
    if not valid(u,v,d,L,K):return None
    return improve(u,v,d,L,K)[-1]

# Given the minimum previous increment at each attainable value y, find
# the maximum y with y+increment<=x. It minimizes the next increment.
def step(states, candidates):
    todo=sorted((y+s,y) for y,s in states.items()); i=0;best=-1;out={}
    for x,U in candidates: # increasing x; U is upper bound on its increment
        while i<len(todo) and todo[i][0]<=x:
            best=max(best,todo[i][1]);i+=1
        if best>=0 and x-best<=U:out[x]=x-best
    return out

@lru_cache(maxsize=80000)
def prefix(u,v,d,L,K,dual):
    S=u+v-2;D=S+d;r=u*v-D;n=L-K
    lo=lower(u,v,d,L,K); B=cap(u,v,d,L,K)
    if B==lo:return frozenset()
    # primal: fixed n, add full labels, variables e=mS-nD+F;
    # dual: fixed K, add labels, variables F.
    start=K if dual else n
    # Latest certainly-zero state of the chosen variable (all earlier slopes zero).
    # In searching positive final excess, every primal prefix F>0,
    # and every dual prefix e>0, by monotonicity.
    def params(m):
        k=K if dual else m-n
        nn=m-k
        delta=k*D-m*d
        return k,nn,delta
    for m in range(L-1,start,-1):
        k,nn,delta=params(m)
        Bm=cap(u,v,d,m,k)
        if (Bm if dual else Bm+delta)==0:
            start=m;break
    states={0:0}
    for m in range(start+1,L+1):
        k,nn,Delta=params(m); Bm=cap(u,v,d,m,k)
        g=lcm(gcd(m,k),gcd(m,r,u),gcd(m,r,v))
        low=lower(u,v,d,m,k)
        cand=[]
        for F in range(low,Bm+1,g):
            e=Delta+F
            if dual and e<=0 or not dual and F<=0:continue
            x=F if dual else e
            U=d if dual else S
            # The block Pluecker bound is valid whenever the corresponding
            # left kernel is nonzero, including when the right kernel is 0.
            if dual:
                b=minres(m,e,k,m>=3 and m*d>=D)
                if b is None:continue
                U-=b
            else:
                a=minres(m,F,nn,m>=u)
                if a is None:continue
                U-=a
            if U>=0:cand.append((x,U))
        states=step(states,cand)
        if not states:return frozenset()
    Delta=K*D-L*d
    return frozenset((x if dual else x-Delta) for x in states if (x if dual else x-Delta)>lo)

def refined(u,v,d,L,K):
    B=cap(u,v,d,L,K);lo=lower(u,v,d,L,K)
    if B==lo:return B,B,B
    p=prefix(u,v,d,L,K,False)
    A=max(p,default=lo)
    if not p:return B,A,A
    q=prefix(u,v,d,L,K,True)
    return B,A,max(p&q,default=lo)

def local(U=10,V=42):
    C=Counter();ex=[]
    for u in range(4,U+1):
      for v in range(u,V+1):
       S=u+v-2
       for L in range(u+1,v+1):
        for K in range(2,(L-1)//2+1):
         for d in {K*S//(L-K),(K*S+L-K-1)//(L-K)}:
          if not 2<=d<=v-2:continue
          lo=lower(u,v,d,L,K);old,p,new=refined(u,v,d,L,K)
          C['formats']+=1;C['old_minimal']+=old==lo;C['new_minimal']+=new==lo
          C['primal_improve']+=p<old;C['dual_extra']+=new<p;C['improved']+=new<old
          if old>lo and new==lo and len(ex)<20:ex.append((u,v,d,L,K,old,p,new,lo))
    print('local',U,V,dict(C),'examples',ex,flush=True)

def perfect(U=24,V=130):
    C=Counter();ex=[]
    for u in range(5,U+1):
     for v in range(u,V+1):
      S=u+v-2
      for d in range(2,v-1):
       D=S+d;r=u*v-D
       if r*d%D:continue
       t=r*d//D;n=r-t
       if not v<=n<=(u-1)*(v-1):continue
       g=gcd(D,d);L,K=D//g,d//g
       if not u<L<=v or K==1:continue
       old,p,new=refined(u,v,d,L,K)
       G=lcm(gcd(r,u),gcd(r,v),gcd(r,n));b=r//L
       C['formats']+=1;C['old_minimal']+=old==0;C['new_minimal']+=new==0
       C['primal_improve']+=p<old;C['dual_extra']+=new<p;C['improved']+=new<old
       C['old_global_full']+=b*old<G;C['new_global_full']+=b*new<G
       if b*new<G<=b*old and len(ex)<20:ex.append((u,v,n,r,d,L,K,old,p,new,G,b))
    print('perfect',U,V,dict(C),'examples',ex,flush=True)
if __name__=='__main__':
    local();perfect()
