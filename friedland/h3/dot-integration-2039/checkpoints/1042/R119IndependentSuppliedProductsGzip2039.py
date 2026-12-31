#!/usr/bin/env python3
"""SOURCE ONLY r119-only bounded-gzip independent replay of a *supplied* pinned M.2/O.2 certificate.
No elimination, rank search, RNG seed search, or new row enumeration.
Validate actual product/coordinate labels, old generator continuation,
literal pivot inverse/row-reduced/free-coordinate charts, every supplied
band-stage row-combination identity and true echelon coverage. The proof
must still be checked by exact original Lean source/kernel.
Do not execute without parent authorization and supplied immutable JSON.
"""
from __future__ import annotations
from pathlib import Path
from math import gcd
import argparse, hashlib, json, os, gzip
import numpy as np

PIN={'r119':([13,13,57,119,50],1000003,1,1)}

def matrix(x, shape, p):
    z=np.asarray(x,dtype=np.int64)
    if shape[0]==0 or shape[1]==0:z=z.reshape(shape)
    assert z.shape==shape and np.all(z>=0) and np.all(z<p)
    return z

def mulmod(a,b,p):
    """Exact for pinned matrices, prove all integer sums fit int64 first."""
    assert a.ndim==b.ndim==2 and a.shape[1]==b.shape[0]
    assert np.all(a>=0) and np.all(a<p) and np.all(b>=0) and np.all(b<p)
    assert a.shape[1]*(p-1)**2 < 2**63
    return (a@b)%p

def check_reduce(A,z,want,p,ascending=False):
    m,n=A.shape
    rows,piv,free=z['rows'],z['piv'],z['free']
    assert len(rows)==len(piv)==want and len(set(rows))==want and len(set(piv))==want
    assert all(0<=i<m for i in rows) and all(0<=j<n for j in piv)
    assert free==[j for j in range(n) if j not in set(piv)]
    if ascending:assert piv==sorted(piv)
    V=matrix(z['inv'],(want,want),p)
    R=matrix(z['rref'],(want,n),p)
    K=matrix(z['kernel'],(n,n-want),p)
    assert np.array_equal(mulmod(V,A[np.ix_(rows,piv)],p),np.eye(want,dtype=np.int64))
    assert np.array_equal(mulmod(V,A[rows,:],p),R)
    assert np.array_equal(R[:,piv],np.eye(want,dtype=np.int64))
    assert all(np.all(R[i,:j]==0) for i,j in enumerate(piv))
    # The actual supplied pivot/free chart, constructed from literal RREF.
    assert np.array_equal(K[free,:],np.eye(n-want,dtype=np.int64))
    assert np.array_equal(K[piv,:],(-R[:,free])%p)
    # Extra independent verification of unused equations, though not needed
    # by the containing-kernel-proof theorem itself.
    assert np.all(mulmod(A,K,p)==0)
    return R,K

def main():
    ap=argparse.ArgumentParser();ap.add_argument('key',choices=['r119']);ap.add_argument('certificate',type=Path);ns=ap.parse_args()
    if os.environ.get('H3_P4_R119_EXTRACT_APPROVED')!='1':raise SystemExit('NO RUN WITHOUT PARENT EXPLICIT SINGLE KEY APPROVAL')
    with gzip.open(ns.certificate,'rb') as f: raw=f.read(8*1024*1024+1)
    assert len(raw)<=8*1024*1024
    z=json.loads(raw);xyz,p,seed,pa=PIN[ns.key]
    assert z['key']==xyz and z['prime']==p and z['seed']==seed and z['pass']==pa
    a,b,c,r,e=xyz;l=a+b-2;d=e-l;N=e//gcd(e,d);n0=e;w0=n0+e
    assert (a,b,c,r,e,l,d,N,n0,w0)==(13,13,57,119,50,24,26,25,50,100)
    state=seed;draws=0
    def sample(n):
        nonlocal state,draws
        draws+=n
        v=[]
        for _ in range(n):state=(1664525*state+1013904223)&0xffffffff;v.append(1+(state//16)%(p-1))
        return v
    aa=[(i%b+i//b)%a for i in range(w0)];bb=[i%b for i in range(w0)]
    assert z['I_a']==aa and z['I_b']==bb and len(set(zip(aa,bb)))==w0
    X=[];Y=[]
    for _ in range(n0):X.append(sample(a));Y.append(sample(b))
    assert z['Xactive']==X and z['Yactive']==Y
    X=np.asarray(X,dtype=np.int64);Y=np.asarray(Y,dtype=np.int64)
    radial=(X[:,aa]*Y[:,bb])%p
    _,F=check_reduce(radial,z['radial'],n0,p,p==1000003)
    # Actual full original r-point domain: all non-I cells are exterior
    # basis marks in the exact R112 physical-chart cell order. No extra rank
    # or pivot search: literal active inverse and exterior identity.
    Icoords=list(zip(bb,aa)); ext=[(v,u) for v in range(b) for u in range(a) if (v,u) not in set(Icoords)]
    coords=Icoords+ext
    assert len(ext)==r-n0==69 and len(coords)==a*b==169 and len(set(coords))==169
    forward=[v*a+u for v,u in coords];backward=[forward.index(i) for i in range(a*b)]
    assert all(forward[backward[i]]==i and backward[forward[i]]==i for i in range(a*b))
    XF=np.concatenate([X,np.eye(a,dtype=np.int64)[[u for v,u in ext],:]],axis=0)
    YF=np.concatenate([Y,np.eye(b,dtype=np.int64)[[v for v,u in ext],:]],axis=0)
    assert XF.shape==(r,a) and YF.shape==(r,b)
    uf=[u for v,u in coords];vf=[v for v,u in coords]
    eval_full=(XF[:,uf]*YF[:,vf])%p
    assert np.array_equal(eval_full[:n0,:w0],radial)
    assert np.all(eval_full[n0:,:w0]==0) and np.array_equal(eval_full[n0:,w0:],np.eye(r-n0,dtype=np.int64))
    fullF=np.concatenate([F,np.zeros((len(ext),e),dtype=np.int64)],axis=0)
    assert np.all(mulmod(eval_full,fullF,p)==0)
    rp=z['radial']['piv'];rr=z['radial']['rows'];V0=matrix(z['radial']['inv'],(n0,n0),p)
    assert sorted(rr)==list(range(n0))
    pivotfull=eval_full[np.ix_(rr+list(range(n0,r)),rp+list(range(w0,a*b)))]
    E0=eval_full[np.ix_(rr,list(range(w0,a*b)))]
    invfull=np.zeros((r,r),dtype=np.int64);invfull[:n0,:n0]=V0
    invfull[:n0,n0:]=(-mulmod(V0,E0,p))%p
    invfull[n0:,n0:]=np.eye(r-n0,dtype=np.int64)
    assert np.array_equal(mulmod(invfull,pivotfull,p),np.eye(r,dtype=np.int64))
    assert np.array_equal(fullF[z['radial']['free'],:],np.eye(e,dtype=np.int64))
    assert len(z['arms'])==N==25
    A=[];B=[];Q=[]
    for i,cert in enumerate(z['arms']):
        D=np.zeros((a+b,e),dtype=np.int64)
        for j in range(w0):
            D[aa[j],:]=(D[aa[j],:]+Y[i,bb[j]]*F[j,:])%p
            D[a+bb[j],:]=(D[a+bb[j],:]+X[i,aa[j]]*F[j,:])%p
        # Each actual owner product independently linked to full cell domain.
        H=np.zeros((a+b,a*b),dtype=np.int64)
        for j,(v,u) in enumerate(coords):
            H[u,j]=YF[i,v];H[a+v,j]=XF[i,u]
        assert np.array_equal(mulmod(H,fullF,p),D)
        R,K=check_reduce(D,cert,l,p,p==1000003);A.append(R);B.append(K);Q.append(D[cert['rows'],:])
    maxk=(N*d+e-1)//e
    if r%N:maxk=max(maxk,((r%N)*d+e-1)//e)
    assert len(z['dedicated'])==maxk==13
    for i,cert in enumerate(z['dedicated']):
        daa=matrix(cert['A'],(l,e),p);mix=matrix(cert['mix'],(l,l),p)
        if p==1009:
            assert np.array_equal(daa,A[i])
            assert np.array_equal(mix,matrix(z['arms'][i]['inv'],(l,l),p))
            assert 'paper' not in cert
        else:
            _,K=check_reduce(B[i].T,cert['paper'],d,p,True)
            assert np.array_equal(daa,K.T)
        assert np.array_equal(mulmod(mix,Q[i],p),daa)
        A[i]=daa
    lengths=[N]+([r%N] if r%N else [])
    assert [t['n'] for t in z['tests']]==lengths
    assert [(T['n'],T['k'],T['q'],len(T['stages'])) for T in z['tests']]==[(25,13,12,13),(19,10,9,10)]
    results=[]
    for T,n in zip(z['tests'],lengths):
        k=(n*d+e-1)//e;q=n-k;size=q*d
        assert (T['k'],T['q'])==(k,q) and k*l>=size
        piv={};total_coeff=0;stage_list=iter(T['stages'])
        for i in range(k):
            x=max(0,i*l//d-1);y=min(q,((i+1)*l+d-1)//d+1)
            if x>=q:continue
            S=next(stage_list)
            assert (S['z'],S['x'],S['y'])==(i,x,y) and S['gamma']==sample(q)
            W=(y-x)*d;lo=x*d;hi=y*d
            rawC=np.concatenate([(mulmod(A[i],B[k+j],p)*S['gamma'][j])%p for j in range(x,y)],axis=1)
            C0=matrix(S['input'],(l,W),p);assert np.array_equal(rawC,C0)
            prev,new=S['prior'],S['new'];assert len(prev)==len(set(prev)) and len(new)==len(set(new))
            old=[]
            for t in prev:
                stage,end,row=piv[t];assert stage<i and lo<=t<hi and end<=hi
                v=np.zeros(W,dtype=np.int64);v[t-lo:end-lo]=row;old.append(v)
            V=np.concatenate([C0,np.asarray(old,dtype=np.int64).reshape(len(old),W)],axis=0)
            M=matrix(S['coef'],(len(new),len(V)),p);U=matrix(S['out'],(len(new),W),p)
            assert np.array_equal(mulmod(M,V,p),U)
            for j,t in enumerate(new):
                assert t not in piv and lo<=t<hi and U[j,t-lo]==1 and np.all(U[j,:t-lo]==0)
                piv[t]=(i,hi,U[j,t-lo:].copy())
            total_coeff+=M.size
        assert next(stage_list,None) is None
        assert sorted(piv)==list(range(size))
        results.append({'length':n,'k':k,'q':q,'columns':size,'rows':k*l,'stage_coeff_count':total_coeff})
    assert sum(((n*d+e-1)//e) * (r//N if n==N else 1) for n in lengths)+c==r
    assert draws==1546
    print(json.dumps({'status':'Exact integer/product replay only; no Lean/GridSpan or true residual claimed','inputSHA':hashlib.sha256(raw).hexdigest(),'key':xyz,'p':p,'draws':draws,'full_marks':r,'full_cells':a*b,'exterior_marks':len(ext),'full_radial_inverse_product':True,'full_owner_projection_products':len(z['arms']),'results':results},indent=2))

if __name__=='__main__':main()
