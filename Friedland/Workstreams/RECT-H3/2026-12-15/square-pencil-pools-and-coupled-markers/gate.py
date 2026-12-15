import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent/'../h3_g39'))
sys.path.insert(0,str(Path(__file__).resolve().parent/'../multi-donor-chunks-and-full-windows'))
from explore import fmt,negative,words,find
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow
from collections import Counter
from random import Random

def target_data(M,F,ass,g,C,order=None):
    s=len(M);S=[h for h in range(s) if g in F[h]]
    l=C-M[g]-sum(M[h] for h in S)
    marks=[tuple(gg for gg,n in sorted(a.items()) for _ in range(n)) for a in ass]
    ext=[(h,i) for h in range(s) if h!=g and h not in S for i in range(M[h])]
    tagged=[x for x in ext if x[1]<len(marks[x[0]]) and marks[x[0]][x[1]]==g]
    available={}
    for j in tagged:
        h,_=j
        available[j]={x for x in ext if x[0]==h and (x[1]>=len(marks[h]) or order is not None and order[marks[h][x[1]]]<order[g])}|{j}
    return l,ext,tagged,available

def coverage(K,l,ext,tagged,available,colors):
    I=[set() for _ in range(K)]
    for j,k in zip(tagged,colors):I[k].update(available[j])
    d=[max(0,l-len(v)) for v in I]
    cov=[tuple(k for k in range(K) if x in I[k]) for x in ext]
    return I,d,cov

def matching(K,l,ext,tagged,available,colors,certificate=False):
    I,d,cov=coverage(K,l,ext,tagged,available,colors)
    if not sum(d):return {} if certificate else True
    ts=set(tagged);group={}
    for x,cc in zip(ext,cov):
        key=(1 if x in ts else 2,cc)
        group.setdefault(key,[]).append(x)
    if sum(d)>2*len(ext)-len(tagged):return None
    sz=len(group);end=1+sz+K;rs=[];cs=[];vs=[]
    def add(r,c,v):
        if v:rs.append(r);cs.append(c);vs.append(v)
    for a,((cap,cc),labels) in enumerate(group.items(),1):
        add(0,a,cap*len(labels))
        for k in range(K):
            if d[k] and k not in cc:add(a,1+sz+k,len(labels))
    for k,dd in enumerate(d):add(1+sz+k,end,dd)
    res=maximum_flow(csr_matrix((vs,(rs,cs)),shape=(end+1,end+1),dtype=np.int64),0,end)
    if res.flow_value<sum(d):return None
    if not certificate:return True
    # Each type supplies degree<=cap, each desired coordinate at most once per label.
    # Concatenate demanded coordinates by coordinate, deal cyclically to labels.
    out={x:[] for x in ext}
    for a,((cap,cc),labels) in enumerate(group.items(),1):
        at=0
        for k in range(K):
            for _ in range(int(res.flow[a,1+sz+k])):
                out[labels[at%len(labels)]].append(k);at+=1
        assert all(len(out[x])<=cap and len(set(out[x]))==len(out[x]) for x in labels)
    return out

def colors_options(K,tagged,available,rng=None):
    n=len(tagged)
    # use distinct directions if possible; otherwise distribute coverage greedily
    if n<=K:yield list(range(n));return
    I=[set() for _ in range(K)];colors=[]
    for j in tagged:
        k=min(range(K),key=lambda k:(-len(available[j]-I[k]),len(I[k]),k))
        colors.append(k);I[k].update(available[j])
    yield colors
    yield [j%K for j in range(n)]
    if rng is not None:
        for _ in range(3):
            yield [rng.randrange(K) for _ in tagged]

def old_global(K,l,n,u,tagged,avail):
    if l<=0:return True
    if u>K or any(len(avail[j])-1<l for j in tagged):return False
    kp=K-u
    if kp==0:return True
    z=min(u,kp-1)
    return kp*l<=2*n-u and n-l>=z+(kp-1-z)//2

def gate(A,B,C,M,F,ass,order=None,rng=None):
    R=sum(M);K=[2*B-v for v in M];D=[v-B for v in M];s=len(M)
    if any(sum(a.values())>D[h]-sum(K[g]-2 for g in F[h]) or any(g==h or g in F[h] for g in a) for h,a in enumerate(ass)):return None
    cert=[];old=True;gaps=[]
    for g,k in enumerate(K):
        l,ext,tagged,avail=target_data(M,F,ass,g,C,order)
        if l<=0:cert.append(None);continue
        n=len(ext);u=len(tagged)
        og=old_global(k,l,n,u,tagged,avail);old=old and og
        if og:cert.append(None);continue
        if B<2*k:return None
        found=None
        for colors in colors_options(k,tagged,avail,rng):
            if matching(k,l,ext,tagged,avail,colors) is not None:
                found=colors;break
        if found is None:return None
        cert.append(found);gaps.append((g,k,l,n,u,[len(avail[j]) for j in tagged]))
    return old,cert,gaps

def search(N=40000,seed=42):
    rng=Random(seed);co=Counter();best={}
    for it in range(N):
        s=rng.randrange(3,18);A=2*s;B=rng.randrange(5,60)
        C=rng.randrange(A+B-1,(A-1)*(B-1))
        L,s,r,m,q,*_=fmt(A,B,C)
        if not q:continue
        x=list(next(words(s,q))) if it%2 else [0]*(s-q)+[1]*q
        rng.shuffle(x);M=[m+i for i in x];K=[2*B-v for v in M];D=[v-B for v in M]
        w=min(s-2,min(D)//max(1,max(K)-2))
        if w and it%7==0:w-=1
        F=[{(h+j)%s for j in range(1,w+1)} for h in range(s)]
        d=[D[h]-sum(K[g]-2 for g in F[h]) for h in range(s)]
        if min(d)<0:continue
        # choose marks to cover expected shortages; repeated directions can be used
        n=[r-M[g]-sum(M[h] for h in range(s) if g in F[h]) for g in range(s)]
        l=[C-r+n[g] for g in range(s)]
        # ignore cases where standard ordinary graph already passes, or wide impossible
        needs=[max(0,K[g]*l[g]-2*n[g]) for g in range(s)]
        if not any(needs):continue
        if sum(needs)>sum(d[h]*M[h] for h in range(s)):continue
        ass=[{} for _ in range(s)]
        if it%3==0:
            for h in range(s):
                g=(h+w+1)%s
                if needs[g]:ass[h][g]=d[h]
        else:
            # choose greedy deficit balance, conservative mark gain based on max source marks
            for h in rng.sample(range(s),s):
                for j in range(d[h]):
                    gs=[g for g in range(s) if g!=h and g not in F[h] and needs[g]>0]
                    if not gs:break
                    g=max(gs,key=lambda g:(needs[g],rng.random()))
                    ass[h][g]=ass[h].get(g,0)+1
                    needs[g]-=max(1,min(l[g],M[h]-d[h]+1)-1)
        if not any(ass):continue
        sol=gate(A,B,C,M,F,ass,rng=rng)
        if sol is None or sol[0]:continue
        co['new']+=1
        neg,t=negative(A,B,C);key=(neg,any(len(a)>1 for a in ass),t if neg else 0,find(A,B,C) is None)
        v=(A*B*C,A,B,C,M,[sorted(a) for a in F],ass,sol)
        if key not in best or v[0]<best[key][0]:
            best[key]=v;print('found',key,v,flush=True)
    print(co,'best',best,flush=True)
if __name__=='__main__':search()
