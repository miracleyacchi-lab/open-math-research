"""Exact finite field audits for the overlap-factor carry construction."""
from collections import Counter
from itertools import product
import numpy as np
from math import ceil

P=1000003
T=2

def rank(M,p):
    A=np.asarray(M,dtype=np.int64).copy()%p
    n,m=A.shape; i=0
    for j in range(m):
        ids=np.flatnonzero(A[i:,j])
        if not len(ids):continue
        h=i+int(ids[0]);A[[i,h]]=A[[h,i]];A[i]=A[i]*pow(int(A[i,j]),-1,p)%p
        if i+1<n:A[i+1:]=(A[i+1:]-A[i+1:,j,None]*A[i])%p
        i+=1
        if i==n:break
    return i

def poly(roots,p):
    f=[1]
    for x in roots:
        g=[0]*(len(f)+1)
        for i,y in enumerate(f):g[i]=(g[i]-x*y)%p;g[i+1]=(g[i+1]+y)%p
        f=g
    return f

def peval(f,x,p):
    y=0
    for z in reversed(f):y=(y*x+z)%p
    return y

def basis(f,d,K,p):
    assert len(f)+d-1==K
    out=np.zeros((d,K),dtype=np.int64)
    for i in range(d):out[i,i:i+len(f)]=f
    return out

def offsets(b,v,n,w):
    """Greedy disjoint intervals of length w, all starts allowed by the proof."""
    if not w:return []
    out=[];end=-1
    for x,j,i in sorted((i*v+j*(b-2),j,i) for i in range(n+1) for j in (0,1)):
        if x>=end:out.append((j,i));end=x+w
    return out

def admissible(a,b,v,m,l):
    if not (v>=2 and l>=1 and 2*l+m<=a):return 0
    if l<=min(v,b-m-v):return 1
    if b-2*l-m>=v-1:return 2
    return 0

def model(a,b,v,m,l,priv,orient,p,eps,mode=None,unsafe=False):
    """First 2*l marks are pairs, next m carry labels. priv[j] bins for carry j;
    final bin is shared if m>=2. orient[j]=(low-row flag, # low private bins)."""
    mode=mode or admissible(a,b,v,m,l)
    assert mode and 2*l+m<=a
    if mode==1:
        B=b-m;D=B-v
        assert l<=min(v,D)
        low=list(range(l));high=list(range(B-l,B))
        if l==v and not unsafe:high=high[1:]+high[:1]
        if not unsafe:assert all(q-p0!=D for p0,q in zip(low,high))
        vals=[x for x in range(B) if x not in low+high]
        assert len(vals)==B-2*l
        V=[pow(T,x,p) for pair in zip(low,high) for x in pair]+[pow(T,-B-5,p)]*m+[pow(T,x,p) for x in vals]
        fx=list(range(D,B))
    else:
        B=b-2*l-m;D=B-(v-2);M=2*b+5
        assert B>=v-1 and D>=1
        lo,hi,out=-M,-3*M,-5*M
        V=[pow(T,x,p) for _ in range(l) for x in (lo,hi)]+[pow(T,out,p)]*m+[pow(T,x,p) for x in range(B)]
        fx=list(range(D,B))+[hi,D+lo]
    assert len(fx)==v
    # Distinct scales per block. Shared bin base=1. In single case all bins high.
    lowbins=set()
    for j,bs in enumerate(priv):lowbins.update(bs[:orient[j][1]])
    ex=[];z=0;neg=0;shared=l-sum(map(len,priv)) if m>=2 else 0
    assert shared>=0
    for j in range(l):
        if m>=2 and j>=l-shared:ex.append(0)
        elif j in lowbins:z+=1;ex.append(z)
        else:neg-=1;ex.append(neg)
    U=[]
    for j,x in enumerate(ex):
        A=pow(T,50*(b+1)*(j-(l-shared)),p) if x==0 else pow(eps,x,p)
        U.extend([A,A*pow(T,D,p)%p])
    for flag,_ in orient:
        if flag:z+=1;U.append(pow(eps,z,p))
        else:neg-=1;U.append(pow(eps,neg,p))
    while len(U)<a:neg-=1;U.append(pow(eps,neg,p))
    assert len(V)==b
    roots=[[U[i]*V[j]%p for j in range(b) if j!=i]+[U[j]*V[i]%p for j in range(a) if j!=i] for i in range(2*l+m)]
    Fs=[[U[2*j]*pow(T,t,p)%p for t in fx] for j in range(l)]
    # Exact common-factor condition and carry coprimality.
    if len(set(sum(Fs,[])))!=l*v:return None
    for j in range(l):
        if Counter(roots[2*j])&Counter(roots[2*j+1])!=Counter(Fs[j]):return None
        for s in range(m):
            if set(Fs[j])&set(roots[2*l+s]):return None
    return U,V,roots,Fs

def cluster_matrix(polys,d,K,l,m,priv,p):
    blocks=[]
    for j in range(l):
        for i in (2*j,2*j+1):
            z=np.zeros((d,K*l),dtype=np.int64);z[:,j*K:(j+1)*K]=basis(polys[i],d,K,p);blocks.append(z)
    shared=list(range(sum(map(len,priv)),l)) if m>=2 else []
    for s in range(m):
        z=np.zeros((d,K*l),dtype=np.int64)
        bins=priv[s]+shared
        for j in bins:z[:,j*K:(j+1)*K]=basis(polys[2*l+s],d,K,p)
        blocks.append(z)
    return np.concatenate(blocks)

def run_cluster(a,b,d,v,m,l,p,seed,full=True,mode=None):
    n,w=divmod(d,v);K=d+a+b-2
    priv=[list(range(j*n,(j+1)*n)) for j in range(m)] if m>=2 else [list(range(l))]
    orient=offsets(b,v,n,w)[:m] if m>=2 else [(0,0)]
    assert len(orient)==m
    rng=np.random.default_rng(seed)
    shared=list(range(m*n,l)) if m>=2 else []
    want=2*l*d+(min(d,l*v) if m==1 else m*n*v+min(len(shared)*v,m*w))
    fails=0
    for trial in range(1,31):
        eps=int(rng.integers(2,p));obj=model(a,b,v,m,l,priv,orient,p,eps,mode=mode)
        if obj is None:fails+=1;continue
        U,V,roots,Fs=obj
        polys=[poly(R,p) for R in roots]
        # Direct quotient evaluation map, separate from full polynomial coefficient matrix.
        ev=np.zeros((l*v,m*d),dtype=np.int64)
        for s in range(m):
            for j in priv[s]+shared:
                for t,x in enumerate(Fs[j]):
                    ev[j*v+t,s*d:(s+1)*d]=[peval(polys[2*l+s],x,p)*pow(x,i,p)%p for i in range(d)]
        er=rank(ev,p)
        if er!=want-2*l*d:fails+=1;continue
        if full:assert rank(cluster_matrix(polys,d,K,l,m,priv,p),p)==want
        return fails,(U,V,priv,orient),want
    raise AssertionError((a,b,d,v,m,l,p,fails))

def count_coverage():
    counts=Counter();examples={}
    def pencil(u,v,w,r):
        if w%2:return False
        k=w//2
        m=max(2,(2*(u*v-r)+u+v-3)//(u+v-2))
        return m<=min(u,v,r) and k*m<=r
    def check(a,b,c,r,plateau=False):
        h=a+b-2;R=(a-1)*(b-1);d=R+1-r;k=r-c;v=h-d;e=r-2*k
        if not (2<=v<d and k>0 and e>0 and e*d>2*k):return
        n,w=divmod(d,v);opts=[]
        for m in range(1,min(len(offsets(b,v,n,w)) if w else 1,e)+1):
            B=(m*w+v-1)//v;l=m*n+B;mode=admissible(a,b,v,m,l)
            rem=e%m;need=e*n+(e//m)*B+(rem*w+v-1)//v
            if mode and need<=k:
                kind=3 if mode==2 else 0 if m==1 else 1 if B==1 else 2
                opts.append((kind,m,B,mode))
        if not opts:return
        kind,m,B,mode=min(opts);kind=['single_progress','one_shared_progress','multi_shared_progress','outside_progress'][kind]
        key='plateau_' if plateau else 'format_';counts[key+kind]+=1
        if r*(h+c)==a*b*c:counts[key+kind+'_perfect']+=1
        if plateau and not any(pencil(u,v,w,r) for u,v,w in ((a,b,c),(b,c,a),(a,c,b))):
            counts['H3_'+kind]+=1
            examples.setdefault('H3_'+kind,(a,b,c,r,d,v,k,e,n,w,m,B,mode))
        examples.setdefault(key+kind,(a,b,c,r,d,v,k,e,n,w,m,B,mode))
    for a in range(5,31):
        for b in range(a,61):
            h=a+b-2;R=(a-1)*(b-1)
            for c in range(b,R+1):
                r=(a*b*c+h+c-1)//(h+c);check(a,b,c,r)
            for r in range(1,R):
                c=min(R,r*h//(a*b-r))
                if c>=b and (a*b*c+h+c-1)//(h+c)==r:check(a,b,c,r,True)
    print('COVERAGE',dict(counts));print('EXAMPLES',examples)

if __name__=='__main__':
    # Deterministic stratified sampling, not an infinite proof.
    cases=[]
    for a in range(5,24):
        for b in range(a,33):
            h=a+b-2
            for v in range(2,h//2+1):
                d=h-v
                if d<=v:continue
                n,w=divmod(d,v)
                for m in range(1,min(len(offsets(b,v,n,w)) if w else 1,6)+1):
                    B=(m*w+v-1)//v;l=m*n+B;mode=admissible(a,b,v,m,l)
                    if mode:cases.append((a,b,d,v,m,l,mode,B))
    rng=np.random.default_rng(20261204);chosen=[]
    for key in sorted({(x[4],x[6],x[7]>1) for x in cases}):
        pool=[x for x in cases if (x[4],x[6],x[7]>1)==key]
        ids=rng.choice(len(pool),size=min(len(pool),2),replace=False);chosen.extend(pool[i] for i in ids)
    chosen += [(5,6,6,3,1,2,1,0),(8,14,12,8,2,3,1,1),(11,19,16,12,3,4,1,1),(14,25,21,16,4,5,1,1),(7,9,9,5,1,1,1,0),(13,20,19,12,3,5,1,2),(11,14,19,4,1,5,2,1)]
    total=fail=0;by=Counter()
    for a,b,d,v,m,l,mode,B in chosen:
        assert d+v==a+b-2
        for p in (1000003,1000033):
            f,_,want=run_cluster(a,b,d,v,m,l,p,seed=100000*a+1000*b+10*d+m+p,mode=mode,full=(2*l+m)*d<=250)
            fail+=f;total+=1;by[(m,mode)]+=1
    print('CLUSTERS',total,'by_carries_and_mode',dict(by),'collision_or_rank_retries',fail,flush=True)
    # Naive pairing with difference exactly D violates the gcd condition.
    bad=model(5,6,2,1,2,[[0,1]],[(0,0)],1000003,137,mode=1,unsafe=True)
    assert bad is None
    print('UNSAFE_EQUAL_SHIFT_PAIR_REJECTED',flush=True)
    count_coverage()
