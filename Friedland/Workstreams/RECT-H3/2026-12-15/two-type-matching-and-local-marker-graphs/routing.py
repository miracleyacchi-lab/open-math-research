from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent/'../h3_g39'))
from explore import fmt
from math import ceil

def params(A,B,C):
    L,s,R,m,q,*_=fmt(A,B,C)
    if not(A%2==0 and A>=6 and B>=5 and L<C<(A-1)*(B-1) and m>=B and 0<q<s and 2*B-m>=3):return
    ns=(s-q,q);Ms=(m,m+1);Ks=(2*B-m,2*B-m-1)
    Ds=tuple(max(0,K*(C-M)-2*(R-M)) for K,M in zip(Ks,Ms))
    G=tuple(tuple(M*min(M-B,K-2) for M in Ms) for K in Ks)
    return ns,Ms,Ks,Ds,G

def route(A,B,C):
    z=params(A,B,C)
    if z is None:return
    ns,Ms,Ks,Ds,G=z
    n0,n1=ns;s=n0+n1
    opts=[]
    for t in range(2):
        a,b=G[t];delta=Ds[t];o=[]
        for l in range(n0-(t==0)+1):
            x=max(0,delta-a*l)
            h=(x+b-1)//b if b else (n1+1 if x else 0)
            if h<=n1-(t==1) and (not o or h<o[-1][1]):o.append((l,h))
        if not o:return
        opts.append(o)
    # dynamic programming only in number of low donors used; high counts minimize.
    states={0:(0,[])}
    for t in [0]*n0+[1]*n1:
        nxt={}
        for L,(H,plan) in states.items():
            for l,h in opts[t]:
                if L+l>n0 or H+h>n1:continue
                if L+l not in nxt or H+h<nxt[L+l][0]:nxt[L+l]=(H+h,plan+[(l,h)])
        states=nxt
        if not states:return
    L,(H,plan)=min(states.items(),key=lambda item:sum((item[0],item[1][0])))
    return z,plan

def match(plan,n0):
    s=len(plan);ans=[[] for _ in range(s)]
    for u,senders in enumerate([range(n0),range(n0,s)]):
        dest=[g for g,ab in enumerate(plan) for _ in range(ab[u])]
        match={}
        def assign(i,seen):
            g=dest[i]
            for h in senders:
                if h==g or h in seen:continue
                seen.add(h)
                if h not in match or assign(match[h],seen):
                    match[h]=i;return True
            return False
        for i in range(len(dest)):
            assert assign(i,set())
        for h,i in match.items():ans[h].append(dest[i])
    return ans
if __name__=='__main__':
    from collections import Counter
    from random import Random
    rng=Random(45);co=Counter();best={}
    shapes={(A,B,C) for A in range(6,42,2) for B in range(5,26) for C in range(A+B-1,min((A-1)*(B-1),5*A+5))}
    shapes|={(A,B,C) for _ in range(30000) for A,B in [(2*rng.randrange(3,70),rng.randrange(5,80))] for C in [rng.randrange(A+B-1,(A-1)*(B-1))]}
    for A,B,C in sorted(shapes):
        out=route(A,B,C)
        if not out:continue
        z,pl=out;ns,Ms,Ks,Ds,G=z
        ss=ns[0]*((Ds[0]+G[0][1]-1)//G[0][1])
        co['all']+=1
        if Ds[1]>0 or ss>ns[1]:
            key='high_positive' if Ds[1]>0 else 'star_fail'
            co[key]+=1
            w=(A*B*C,A,B,C,z,pl,match(pl,ns[0]))
            if key not in best or w<best[key]:best[key]=w;print(key,w,flush=True)
    print(co,best,flush=True)
