"""Repeated marker layout: scalar (two globally unmarked axes) and exact flow."""
import sys
from pathlib import Path
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base/'../h3_g47'))
from hall import Flow
from collections import Counter
from itertools import combinations
from random import Random

def packed(K,l,N,src,U):
    # Each element of src is a mark's source; at most K-2 different coordinates active.
    # Assign distinct coordinates per source where possible; no oversaturation per axis.
    p=len(src);k=K-2
    if not p:return ([],{},0) if K*l<=2*N else None
    if k<1 or p>k*l:return
    co=Counter(src)
    if max(co.values())>k:return
    used=[0]*k;marks=[0]*k;ass=[None]*p
    # greedy large evaluation supply first; balance across least occupied axis.
    for h in sorted(co,key=lambda h:(-U[h],-co[h],h)):
        pos=[j for j,x in enumerate(src) if x==h]
        loc=sorted(range(k),key=lambda a:(used[a]+marks[a],marks[a],a))[:len(pos)]
        for j,a in zip(pos,loc):
            if marks[a]>=l:return
            ass[j]=a;used[a]+=U[h];marks[a]+=1
    gain=sum(min(l-m,u) for m,u in zip(marks,used))
    if K*l-2*N>gain:return
    ev={}
    left=[l-m for m in marks]
    for j,(h,a) in enumerate(zip(src,ass)):
        ev[j]=min(U[h],left[a]);left[a]-=ev[j]
    assert sum(ev.values())==gain
    return ass,ev,gain

def layout(K,l,marker,reserved):
    # marker[i]=coordinate (or -1); reserved[i] derivative coordinate set
    N=len(marker);assert N==len(reserved)
    p=sum(a>=0 for a in marker)
    r=[0]*K
    for i,aa in enumerate(reserved):
        assert marker[i]<0 or not aa
        for a in aa:r[a]+=1
        if marker[i]>=0:r[marker[i]]+=1
    assert max(r,default=0)<=l
    d=[l-u for u in r]
    S=K+N;T=S+1;f=Flow(T+1);arcs={}
    for a,x in enumerate(d):f.add(S,a,x)
    for i,aa in enumerate(reserved):
        for a in range(K):
            if a==marker[i] or a in aa:continue
            arcs[a,i]=f.add(a,K+i,1)
        f.add(K+i,T,1 if marker[i]>=0 else 2)
    if f.max(S,T)!=sum(d):return
    out=[]
    for i,a in enumerate(marker):
        v=([a] if a>=0 else [])+[b for b in range(K) if (b,i) in arcs and arcs[b,i][1]==0]
        out.append(tuple(v))
    return out

def brute(K,l,marker,reserved):
    N=len(marker);r=[sum(a==m or a in rr for m,rr in zip(marker,reserved)) for a in range(K)]
    d=[l-x for x in r];assert min(d)>=0
    for k in range(1,K+1):
      for c in combinations(range(K),k):
        S=set(c)
        cap=sum(min(1 if m>=0 else 2,len(S-rr-{m})) for m,rr in zip(marker,reserved))
        if sum(d[a] for a in S)>cap:return False
    return True

def test():
    rng=Random(4801);co=Counter()
    for _ in range(8000):
        K=rng.randrange(3,11);l=rng.randrange(1,15);N=l+rng.randrange(0,25);k=K-2
        r=[0]*K;marker=[];reserved=[]
        for i in range(N):
            avail=[a for a in range(k) if r[a]<l]
            if avail and rng.random()<.45:
                a=rng.choice(avail);marker.append(a);reserved.append(set());r[a]+=1
            else:
                aa=set(rng.sample(avail,rng.randrange(min(4,len(avail))+1)));marker.append(-1);reserved.append(aa)
                for a in aa:r[a]+=1
        p=sum(m>=0 for m in marker);G=sum(map(len,reserved));e=K*l-2*N<=G
        assert e==bool(layout(K,l,marker,reserved))
        assert e==brute(K,l,marker,reserved)
        co['all']+=1;co['passing']+=e;co['repeated passing']+=e and p>k;co['marks greater than K passing']+=e and p>K
    print('PASS',co,flush=True)
if __name__=='__main__':test()
