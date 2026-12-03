#!/usr/bin/env python3
"""Exact regressions for F036 complement-diagonal perturbation.
The universal result is proved symbolically, not by these finite checks.
Dependencies: numpy, numba. Run with --small for quick independent tests.
"""
import argparse
from itertools import product
import numpy as np
from numba import njit

@njit
def rankmod(M,p,iv):
    M=M.copy(); nr,nc=M.shape; rank=0
    for j in range(nc):
        if rank==nr: break
        i=rank
        while i<nr and M[i,j]==0:i+=1
        if i==nr:continue
        for h in range(j,nc):M[rank,h],M[i,h]=M[i,h],M[rank,h]
        a=iv[M[rank,j]]
        for h in range(j,nc):M[rank,h]=M[rank,h]*a%p
        for i in range(rank+1,nr):
            a=M[i,j]
            if a:
                for h in range(j,nc):M[i,h]=(M[i,h]-a*M[rank,h])%p
        rank+=1
    return rank

def rank_independent(M,p):
    # Independent RREF elimination with reverse pivot order and column-oriented updates.
    M=M.copy()%p; nr,nc=M.shape; k=0
    for j in reversed(range(nc)):
        if k==nr: break
        inds=np.flatnonzero(M[k:,j]);
        if not len(inds):continue
        i=k+int(inds[0]); M[[k,i]]=M[[i,k]]
        M[k,:]=M[k,:]*pow(int(M[k,j]),-1,p)%p
        v=M[:,j].copy();v[k]=0
        M=(M-v[:,None]*M[k,:])%p;k+=1
    return k

def nullspace(M,p):
    M=M.copy()%p;nr,nc=M.shape;piv=[];r=0
    for j in range(nc):
        if r==nr:break
        idx=np.flatnonzero(M[r:,j]);
        if not len(idx):continue
        i=r+int(idx[0]);M[[r,i]]=M[[i,r]]
        M[r,:]=M[r,:]*pow(int(M[r,j]),-1,p)%p
        v=M[:,j].copy();v[r]=0;M=(M-v[:,None]*M[r,:])%p
        piv.append(j);r+=1
    free=[j for j in range(nc) if j not in set(piv)]
    N=np.zeros((nc,len(free)),dtype=np.int64)
    for k,j in enumerate(free):N[j,k]=1;N[piv,k]=-M[:r,j]%p
    return N

def setup(k,A,B,c,p):
    a,b=k*A,k*B
    labels=[(h,i,l,j) for h in range(k) for i in range(A) for l in range(k) if h!=l for j in range(B)]
    r=len(labels); assert r==k*(k-1)*A*B and p>r
    ix={q:t for t,q in enumerate(labels)}
    rows=[[] for _ in range(a)];cols=[[] for _ in range(b)]
    S=[]
    for t,(h,i,l,j) in enumerate(labels):
        ii=h*A+i;jj=l*B+j;S.append((ii,jj));rows[ii].append(t);cols[jj].append(t)
    z=np.array([[pow(t+1,h,p) for h in range(c)] for t in range(r)],dtype=np.int64)
    # Structural test: all labels used by the proof are distinct, and count exactly cmax.
    for g,i,j in product(range(k),range(A),range(B)):
        base=set(rows[g*A+i]+cols[g*B+j]);
        pv={t for t,(h,u,l,v) in enumerate(labels) if h!=g and u==i and not (l==g and v==j)}
        qv={t for t,(h,u,l,v) in enumerate(labels) if l!=g and v==j and not (h==g and u==i)}
        extra={t for t,(h,u,l,v) in enumerate(labels) if h!=g and l!=g and u==(i-1)%A and v==(j-1)%B}
        assert not base & (pv|qv|extra) and not extra & (pv|qv)
        assert len(pv&qv)==(k-1)*(k-2)
        assert len(base|pv|qv|extra)==(k-1)*(k*(A+B)-2)
    rng=np.random.default_rng(20261202+k*10000+A*1000+B*10+p)
    for attempt in range(1,101):
        u=rng.integers(0,p,size=r,dtype=np.int64);v=rng.integers(0,p,size=r,dtype=np.int64)
        good=True
        for t,(h,i,l,j) in enumerate(labels):
            for g in range(k):
                if g in (h,l):continue
                s=ix[h,i,g,j];s2=ix[h,i,g,(j+1)%B]
                q=ix[g,i,l,j];q2=ix[g,(i+1)%A,l,j]
                # Clear denominators of alpha*beta' - beta*alpha'.
                w=(int(u[s])*int(v[q2])*(t-q)*(t-s2)-int(v[q])*int(u[s2])*(t-s)*(t-q2))%p
                if w==0:good=False;break
            if not good:break
        if good:break
    else:raise AssertionError('coefficient search failed')
    return labels,ix,rows,cols,S,z,u,v,attempt

def perturbations(k,A,B,labels,u,v,delta,p):
    r=len(labels);P=np.zeros((r,k*A),dtype=np.int64);Q=np.zeros((r,k*B),dtype=np.int64)
    for t,(h,i,l,j) in enumerate(labels):
        for g in range(k):
            if h!=g:
                P[t,g*A+i]=t+1
                if l==g:P[t,g*A+(i+1)%A]=delta*u[t]%p
            if l!=g:
                Q[t,g*B+j]=t+1
                if h==g:Q[t,g*B+(j+1)%B]=delta*v[t]%p
    return P,Q

def first_order(k,A,B,c,p,data,P,Q,iv):
    labels,ix,rows,cols,S,z,u,v,attempt=data;w=max(0,c-(k-1)*(A+B))
    dims=[]
    for g in range(k):
        N={}
        for i,j in product(range(A),range(B)):
            mat=z[rows[g*A+i]+cols[g*B+j],:]
            N[i,j]=nullspace(mat,p)
            assert N[i,j].shape==(c,w) and not np.any(mat@N[i,j]%p)
        eq=[]
        for s,(h,i,l,j) in enumerate(labels):
            if l==g:
                for t in rows[h*A+i]:
                    if t==s:continue
                    line=np.zeros(A*B*w,dtype=np.int64)
                    for u in range(A):
                        st=(u*B+j)*w
                        line[st:st+w]=(P[t,g*A+u]-P[s,g*A+u])*(z[t]@N[u,j])%p
                    eq.append(line)
            if h==g:
                for t in cols[l*B+j]:
                    if t==s:continue
                    line=np.zeros(A*B*w,dtype=np.int64)
                    for v in range(B):
                        st=(i*B+v)*w
                        line[st:st+w]=(Q[t,g*B+v]-Q[s,g*B+v])*(z[t]@N[i,v])%p
                    eq.append(line)
        mat=np.array(eq,dtype=np.int64).reshape(len(eq),A*B*w)
        rank=rankmod(mat,p,iv)
        if A*B*w<=300: assert rank_independent(mat,p)==rank
        dims.append((rank,A*B*w,len(eq)))
    return dims

def original(k,A,B,c,p,data,P,Q,eps,iv):
    labels,ix,rows,cols,S,z,u,v,attempt=data;a,b=k*A,k*B;r=len(S)
    M=np.zeros((a,b,c,r*(a+b+c)),dtype=np.int64)
    for t,(i,j) in enumerate(S):
        x=P[t]*eps%p;y=Q[t]*eps%p;x[i]=(x[i]+1)%p;y[j]=(y[j]+1)%p
        off=t*(a+b+c);zz=z[t]
        for ii in range(a):M[ii,:,:,off+ii]=y[:,None]*zz[None,:]%p
        for jj in range(b):M[:,jj,:,off+a+jj]=x[:,None]*zz[None,:]%p
        for kk in range(c):M[:,:,kk,off+a+b+kk]=x[:,None]*y[None,:]%p
    M=M.reshape(a*b*c,-1)
    return rankmod(M,p,iv),M.shape

def run(k,A,B,p,full=True):
    c=(k-1)*(k*(A+B)-2);r=k*(k-1)*A*B;a,b=k*A,k*B
    assert r*(a+b+c-2)==a*b*c
    iv=np.array([0]+[pow(i,-1,p) for i in range(1,p)],dtype=np.int64)
    data=setup(k,A,B,c,p)
    P,Q=perturbations(k,A,B,data[0],data[6],data[7],0,p)
    base=first_order(k,A,B,c,p,data,P,Q,iv)
    # Each missing cell retains (k-1)(k-2) directions at zero second perturbation.
    assert all(D-rank==A*B*(k-1)*(k-2) for rank,D,E in base)
    for delta in range(1,31):
        P,Q=perturbations(k,A,B,data[0],data[6],data[7],delta,p)
        got=first_order(k,A,B,c,p,data,P,Q,iv)
        if all(rank==D for rank,D,E in got):break
    else:raise AssertionError(('residual search failed',k,A,B,got))
    print(f'GLOBAL_RESIDUAL {a}x{b}x{c} r={r} GF({p}) groups={k} each={got[0]} before={base[0][0]} delta={delta} coefficient_attempt={data[-1]}',flush=True)
    if full:
        for eps in range(1,11):
            rk,shape=original(k,A,B,c,p,data,P,Q,eps,iv)
            if rk==a*b*c:break
        assert rk==a*b*c,(rk,shape)
        print(f'ORIGINAL_FULL {a}x{b}x{c} rank={rk}/{a*b*c} matrix={shape} eps={eps}',flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--small',action='store_true');opts=ap.parse_args()
    for k,A,B in [(2,2,2),(3,2,2),(3,2,3)]:run(k,A,B,1009)
    if not opts.small:
        run(4,2,2,1009)
        for k,A,B in [(3,2,2),(4,2,2)]:run(k,A,B,1013,full=False)
        for k,A,B in [(3,4,5),(4,3,4),(5,2,3),(6,2,2)]:run(k,A,B,1009,full=False)
    print('ALL_F036_REGRESSIONS_PASSED (not a proof of the general theorem)',flush=True)
