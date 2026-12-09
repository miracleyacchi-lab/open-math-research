#!/usr/bin/env python3
"""Exact modular verification of row-collision transport.
Integer factors fixed by SHA256; no rank-dependent resampling.
Uses float64 GEMM only for integer dot products with rigorous <2**53 bound.
All elimination, division and remainder operations are modulo p.
"""
import hashlib, sys, argparse
import numpy as np
from itertools import combinations

def vectors(tag,n,d):
    return np.array([[int.from_bytes(hashlib.sha256(f'{tag}/{i}/{j}'.encode()).digest()[:4],'big')%10007 for j in range(d)] for i in range(n)],dtype=np.int64)

def echelon(A,p,block=32):
    # Block elimination: apply swaps and elimination to the panel, and to the
    # right side of the pivot rows; delay lower trailing update until panel end.
    M=np.array(A,dtype=np.int64,copy=True)%p
    nr,nc=M.shape; assert min(nr,nc)*p*p < 2**53
    row=0;piv=[]
    for start in range(0,nc,block):
        end=min(start+block,nc); base=row
        if row==nr: break
        # trailing block is unchanged for unprocessed rows; coefficients
        # of previous panel pivot rows follow swaps.
        C=np.zeros((nr,end-start),dtype=np.int64)
        for j in range(start,end):
            inds=np.flatnonzero(M[row:,j])
            if not len(inds): continue
            k=row+int(inds[0]); M[[row,k]]=M[[k,row]];C[[row,k]]=C[[k,row]]
            t=row-base
            if t and end<nc:
                v=C[row,:t].astype(np.float64)@M[base:row,end:].astype(np.float64)
                M[row,end:]=(M[row,end:]-v.astype(np.int64))%p
            M[row,j:]=M[row,j:]*pow(int(M[row,j]),-1,p)%p
            if row+1<nr:
                f=M[row+1:,j].copy(); C[row+1:,t]=f
                M[row+1:,j:end]=(M[row+1:,j:end]-f[:,None]*M[row,j:end])%p
            piv.append(j);row+=1
            if row==nr: break
        t=row-base
        if t and row<nr and end<nc:
            v=C[row:,:t].astype(np.float64)@M[base:row,end:].astype(np.float64)
            M[row:,end:]=(M[row:,end:]-v.astype(np.int64))%p
    return M[:row],piv

def kernel(A,p):
    E,pc=echelon(A,p);d=A.shape[1];free=sorted(set(range(d))-set(pc));K=np.zeros((d,len(free)),dtype=np.int64)
    K[free,np.arange(len(free))]=1
    for i,j in reversed(list(enumerate(pc))): K[j]=-(E[i,j+1:]@K[j+1:])%p
    assert not np.any((A@K)%p)
    return K,len(pc)

def simple_rank(A,p):
    A=A.copy()%p;h=0
    for j in range(A.shape[1]):
        nz=np.flatnonzero(A[h:,j])
        if not len(nz):continue
        k=h+int(nz[0]);A[[h,k]]=A[[k,h]];A[h,j:]=A[h,j:]*pow(int(A[h,j]),-1,p)%p
        A[h+1:,j:]=(A[h+1:,j:]-A[h+1:,j,None]*A[h,j:])%p;h+=1
        if h==len(A):break
    return h

def layout(j):
    a=4*j+3;m=2*j*(4*j+1);r=4*j*j*a;lo=2*j;n=lo+1
    groups=[];off=0
    for h in range(m):
        t=lo if h<lo else n
        groups.append(list(range(off,off+t)));off+=t
    assert off==r and r*(a+2*m-2)==a*m*m
    # Pure cross columns and one shared two-column bundle per high pair.
    pure=[[] for _ in groups]; mixed=[]
    for h in range(lo):
        recv=(h+1)%lo
        pure[recv].extend((x,z) for x in groups[h] for z in groups[h] if x!=z)
    pairs=(m-lo)//2
    for k in range(pairs):
        gA=lo+2*k;gB=gA+1;hA=lo+2*((k+1)%pairs);hB=hA+1;low=k//(2*j)
        assert low<lo and len({gA,gB,hA,hB})==4
        # zero-based indices: higher index wins. A: chunk at index j;
        # B: chunk at index j+1. Reserve the first pair of A for hA+hB.
        for g,h,cut in [(gA,hA,j),(gB,hB,j+1)]:
            G=groups[g]
            for u,v in combinations(range(n),2):
                edges=[(G[u],G[v]),(G[v],G[u])]
                if g==gA and v==1: mixed.append((hA,hB,edges));continue
                pure[low if v==cut else h].extend(edges)
    dl=12*j*j+2*j;dh=4*j*j-1
    assert all(len(pure[h])==(dl if h<lo else dh-1) for h in range(m))
    all_edges=[e for E in pure for e in E]+[e for _,_,E in mixed for e in E]
    assert len(all_edges)==len(set(all_edges))==sum(len(G)*(len(G)-1) for G in groups)==lo*dl+(m-lo)*dh
    return a,m,r,groups,pure,mixed

def run(j,p):
    a,m,r,G,P,M=layout(j);X=vectors(f'collision/{j}/x',r,a);Z=vectors(f'collision/{j}/z',r,m)
    pair={h:edges for h1,h2,edges in M for h in [h1,h2]};values={};fails=[]
    for h,g in enumerate(G):
        U,rX=kernel(X[g],p);V,rZ=kernel(Z[g],p);n=len(g)
        if rX!=n or rZ!=n: fails.append(('own',h,rX,rZ));continue
        xx=X@U%p;zz=Z@V%p
        other=np.array(sorted(set(range(r))-set(g)))
        E= P[h];I=np.array([i for i,k in E],dtype=int);J=np.array([k for i,k in E],dtype=int)
        # Own full conditions reduce to this quotient. Other diagonal radials
        # and transported off-diagonals are actual products of shared factors.
        A=(xx[other,:,None]*zz[other,None,:]).reshape(len(other),-1)%p
        B=(xx[I,:,None]*zz[J,None,:]).reshape(len(E),-1)%p
        mat=np.concatenate((A,B),axis=0);K,rk=kernel(mat,p);expected=0 if h<2*j else 1
        if K.shape[1]!=expected: fails.append(('row',h,K.shape[1],expected));continue
        if expected:
            vals=[]
            for i,k in pair[h]:vals.append(int((np.outer(xx[i],zz[k]).ravel()@K[:,0])%p))
            values[h]=vals
    determinants=[]
    for h1,h2,_ in M:
        if h1 not in values or h2 not in values: continue
        x,y=values[h1],values[h2];det=(x[0]*y[1]-x[1]*y[0])%p;determinants.append(det)
        if det==0:fails.append(('split-pair',h1,h2,det))
    print(f'j={j}, p={p}: format={a}x{m}x{m}, r={r}, local_rows={m}, split_pairs={len(M)}, checked_dets={len(determinants)}, failures={fails}, all_full={not fails}',flush=True)
    return not fails

def direct_uniform(a,b,c,n,p):
    r=b*n;L=a+c-2;w=a*c-r;d=w-n*L+n*(n-1)
    assert d>=0 and n*(n-1)>=d and 2*n<=min(a,c)
    X=vectors(f'direct/{a}/{b}/{c}/{n}/x',r,a)%p
    Z=vectors(f'direct/{a}/{b}/{c}/{n}/z',r,c)%p
    out=[]
    for eps in [0,1,2]:
        rows=[]
        for i in range(r):
            y=np.zeros(b,dtype=np.int64);y[i//n]=1;y[(i//n+1)%b]+=eps*(i%n+1)
            for e in np.eye(a,dtype=np.int64): rows.append(np.einsum('i,j,k->ijk',e,y,Z[i]).ravel()%p)
            for e in np.eye(b,dtype=np.int64): rows.append(np.einsum('i,j,k->ijk',X[i],e,Z[i]).ravel()%p)
            for e in np.eye(c,dtype=np.int64): rows.append(np.einsum('i,j,k->ijk',X[i],y,e).ravel()%p)
        A=np.array(rows,dtype=np.int64);rk=len(echelon(A,p)[1]);out.append(rk)
    assert out[0]==a*b*c-b*d
    print(f'direct original {a}x{b}x{c} r={r}, p={p}, eps0/1/2 ranks={out}, full={a*b*c}',flush=True)
    return max(out[1:])==a*b*c

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--j',nargs='+',type=int,default=[2,3]);ap.add_argument('--primes',nargs='+',type=int,default=[1009,1013]);args=ap.parse_args()
    for p in args.primes:
        for n,d in [(11,8),(8,11),(40,40),(52,68),(68,52)]:
            A=vectors(f'echelon/{n}/{d}',n,d); A[-1]=A[0]; K,rk=kernel(A,p);assert rk==simple_rank(A,p)
    for j in range(2,100):
        a=4*j+3;m=2*j*(4*j+1);r=4*j*j*a;n=2*j+1
        assert r*(a+2*m-2)==a*m*m
        assert (a-n)*(m-n)-(r-n)==4*j*j-1
        assert (a-n+1)*(m-n+1)-(r-n+1)==12*j*j+2*j
        assert 4*j*j+8*j<=m-2*j and 4*n+2<=m
    print('echelon independent scalar cross-check PASS; arithmetic controls j=2..99 PASS',flush=True)
    ok=True
    for p in args.primes:
        for a,b,c,n in [(5,6,6,2),(6,5,8,3)]:ok=direct_uniform(a,b,c,n,p) and ok
    for j in args.j:
        for p in args.primes:ok=run(j,p) and ok
    sys.exit(0 if ok else 1)
