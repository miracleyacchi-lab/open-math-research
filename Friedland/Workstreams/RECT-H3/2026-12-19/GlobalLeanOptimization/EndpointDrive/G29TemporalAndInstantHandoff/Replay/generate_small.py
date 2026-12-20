"""Rebuild sparse certificates from the pinned literal small-pair recipes.
Generated outputs are untrusted inputs to the kernel verifier."""
import argparse
import hashlib
import json
from pathlib import Path
from time import perf_counter
import numpy as np

PRIME=1009
SEEDS={(0,1):101,(2,3):106,(4,5):100,(6,7):100}
def read_recipe(path):
    raw=path.read_bytes()
    h=hashlib.sha256(raw).hexdigest()
    assert h=='0d2a57c355857948092912e663b6505d401e29e33d477c22de419f273cc29733'
    x=json.loads(raw)
    assert x['dims']==[25,47,75,608] and x['owner_sizes'][:8]==[1]*8
    return x,h
def shape(rec,pair,seed):
    source=rec['blocks'][','.join(map(str,pair))]['reduced_recipe']
    pair=list(pair)
    ks=set(pair)
    off=[r for r in source if r[0]!=r[1]]
    shared=[r for r in off if set(r[2])==ks]
    assert len(shared)==2
    chosen=sum(([[i,i,[k]] for i in range(608) if i!=k]+[r for r in off if r[2]==[k]] for k in pair),[])+shared
    assert len(chosen)==2208
    def key(r): return (*r[:2],tuple(r[2]))
    look={key(r):i for i,r in enumerate(source)}
    inds=[look[key(r)] for r in chosen]
    assert len(set(inds))==2208
    special=sorted({x for r in off for x in r[:2]}-ks)
    rng=np.random.default_rng(seed)
    grid=[(i,j) for i in range(2,25) for j in range(2,47)]
    rng.shuffle(grid)
    X=np.zeros((608,25),dtype=np.int64)
    Y=np.zeros((608,47),dtype=np.int64)
    for i,k in enumerate(pair):
        X[k,i]=Y[k,i]=1
    for k,(x,y) in zip((i for i in range(608) if i not in ks),grid):
        X[k,x]=Y[k,y]=1
    for k in special:
        for _ in range(3):
            X[k,int(rng.integers(25))]+=rng.choice([-1,1])
            Y[k,int(rng.integers(47))]+=rng.choice([-1,1])
    sx=[[(j,int(z)) for j,z in enumerate(r) if z] for r in X]
    sy=[[(j,int(z)) for j,z in enumerate(r) if z] for r in Y]
    assert all(sx[k]==sy[k]==[(i,1)] for i,k in enumerate(pair))
    rows=[]
    for j,(x,y,ax) in enumerate(chosen):
        for i,k in enumerate(pair):
            if k not in ax: continue
            for Xc,xv in sx[x]:
                for Yc,yv in sy[y]:
                    if Xc!=i and Yc!=i:
                        addr=1104*i+(Xc-int(Xc>i))*46+Yc-int(Yc>i)
                        rows.append((j,addr,xv*yv))
    return chosen,inds,sx,sy,sorted(rows)
def poly(a):
    a=np.array(a,dtype='int64')%PRIME
    z=np.nonzero(a)[0]
    return a[:z[-1]+1] if len(z) else a[:0]
def add(a,b,s=1):
    c=np.zeros(max(len(a),len(b)),dtype='int64')
    c[:len(a)]+=a;c[:len(b)]+=s*b
    return poly(c)
def mul(a,b):
    return poly(np.convolve(a,b)) if len(a) and len(b) else poly([])
def quo(a,b):
    a=poly(a);q=np.zeros(max(0,len(a)-len(b)+1),dtype='int64')
    inv=pow(int(b[-1]),-1,PRIME)
    while len(a)>=len(b):
        k=len(a)-len(b);q[k]=int(a[-1])*inv%PRIME
        a[k:]-=q[k]*b
        a=poly(a)
    return poly(q),a
def xgcd(a,b):
    L,R=np.array([1]),poly([])
    M,N=poly([]),np.array([1])
    while len(b):
        q,r=quo(a,b)
        a,b=b,r
        L,M=M,add(L,mul(q,M),-1)
        R,N=N,add(R,mul(q,N),-1)
    assert len(a)==1
    e=pow(int(a[0]),-1,PRIME)
    return poly(e*L),poly(e*R)
def recurrence(s):
    C=np.zeros(len(s)+1,dtype='int64'); B=C.copy()
    C[0]=B[0]=1
    length, lag, prev=0,1,1
    for j,m in enumerate(s):
        delta=(int(m)+int(C[1:length+1] @ s[j-length:j][::-1]))%PRIME
        if not delta:
            lag+=1
            continue
        backup=C.copy()
        C[lag:]=(C[lag:]-delta*pow(prev,-1,PRIME)*B[:-lag])%PRIME
        if 2*length<=j:
            length=j+1-length; B=backup; prev=delta; lag=1
        else:
            lag+=1
    return length,poly(C[:length+1])
def certificate(source,pair,seed):
    recipe,select,x,y,edges=shape(source,pair,seed)
    i,j,z=np.array(edges,dtype='int64').T
    n=len(recipe)
    rng=np.random.default_rng(42)
    D=rng.integers(1,PRIME,n,dtype='int64')
    u=rng.integers(0,PRIME,n,dtype='int64')
    v0=rng.integers(0,PRIME,n,dtype='int64')
    w=v0.copy()
    s=np.empty(2*n,dtype='int64')
    A=z*D[j]%PRIME
    for t in range(2*n):
        s[t]=(u@w)%PRIME
        nxt=np.zeros(n,dtype='int64')
        np.add.at(nxt,i,A*w[j])
        w=nxt%PRIME
    L,Q=recurrence(s)
    assert L==n and len(Q)==n+1 and Q[0]==1
    full=np.convolve(Q,s)[:2*n]%PRIME
    assert not np.any(full[n:])
    P=poly(full[:n])
    U,V=xgcd(Q,P)
    assert np.array_equal(add(mul(U,Q),mul(V,P)),[1])
    payload=dict(block=pair, seed=seed, prime=PRIME, recipe=recipe, original_row_indices=select,X=x,Y=y,entries=edges)
    payload.update({k:a.tolist() for k,a in dict(D=D,u=u,v=v0,moments=s,P=P,Q=Q,U=U,V=V).items()})
    return payload
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('recipe',type=Path)
    p.add_argument('output',type=Path)
    p.add_argument('--first-only',action='store_true')
    a=p.parse_args()
    rec,h=read_recipe(a.recipe)
    a.output.mkdir(exist_ok=True)
    for pair,seed in SEEDS.items():
        t=perf_counter()
        out=certificate(rec,pair,seed)
        out['pinned_recipe_sha256']=h
        name=a.output/f'g29_small_{pair[0]}_{pair[1]}_krylov.json'
        name.write_text(json.dumps(out,separators=(',',':'))+'\n')
        print(f'{pair} n={len(out["recipe"])} nnz={len(out["entries"])} degQ={len(out["Q"])-1} lcQ={out["Q"][-1]} seconds={perf_counter()-t:.3f}',flush=True)
        if a.first_only: break
