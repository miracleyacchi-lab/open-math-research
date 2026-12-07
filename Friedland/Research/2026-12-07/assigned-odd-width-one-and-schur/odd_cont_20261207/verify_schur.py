#!/usr/bin/env python3
"""Exact local-original-equation verifier of the fixed-core Schur reduction.

Every block is built from genuine rank-one factors. The same marked points
and the same core-kernel basis are used for all blocks. Cross-head
elimination is the independently proved commutator lemma; this script
does not replace the Schur rows with generic random vectors.
"""
from pathlib import Path
import hashlib,json,time
import numpy as np

HERE=Path(__file__).resolve().parent
OUT=HERE/'schur_checks'
OUT.mkdir(exist_ok=True)

def rref(M,p,limit=None):
    M=np.array(M,dtype=np.int64,copy=True)%p
    piv=[];row=0
    for col in range(M.shape[1] if limit is None else limit):
        ix=np.flatnonzero(M[row:,col])
        if not len(ix):continue
        pos=row+int(ix[0]);M[[row,pos]]=M[[pos,row]]
        M[row,col:]=M[row,col:]*pow(int(M[row,col]),-1,p)%p
        use=np.flatnonzero(M[:,col]);use=use[use!=row]
        if len(use):M[use,col:]=(M[use,col:]-M[use,col,None]*M[row,col:])%p
        piv.append(col);row+=1
        if row==len(M):break
    return M,piv

def kernel(M,p):
    R,piv=rref(M,p);free=[j for j in range(M.shape[1]) if j not in piv]
    K=np.zeros((M.shape[1],len(free)),dtype=np.int64)
    K[free,np.arange(len(free))]=1
    if piv:K[piv,:]=-R[:len(piv),free]%p
    assert not np.any((M@K)%p)
    return K,free

def literal_rows(x,y,z,a,m,first=True,coords=None):
    rows=[]
    if first:
        yz=np.outer(y,z).reshape(-1)
        for i in range(a):
            row=np.zeros((a,m*m),dtype=np.int64);row[i]=yz;rows.append(row.reshape(-1))
    if coords is not None:
        for j in coords:
            row=np.zeros((a,m,m),dtype=np.int64);row[:,j,:]=np.outer(x,z);rows.append(row.reshape(-1))
        for j in coords:
            row=np.zeros((a,m,m),dtype=np.int64);row[:,:,j]=np.outer(x,y);rows.append(row.reshape(-1))
    return rows

def invertible(n,p,rng):
    while True:
        M=rng.integers(0,p,(n,n),dtype=np.int64)
        if len(rref(M,p)[1])==n:return M

def one(a,nu,p,coordinate_marks=False):
    h=(a-2+nu)//2;k=(a*nu+3)//4;gamma=4*k-a*nu
    seed=120712000+a*10000+nu*100+p+int(coordinate_marks)
    rng=np.random.default_rng(seed)
    marks=[]
    for l in range(k):
        if coordinate_marks:
            assert k<h and k<a
            x=np.eye(a,dtype=np.int64)[l];y=np.eye(h,dtype=np.int64)[l];z=y.copy()
        else:
            x=rng.integers(0,p,a);y=rng.integers(0,p,h);z=rng.integers(0,p,h)
        marks.append((x,y,z))
    core=np.array([row for f in marks for row in literal_rows(*f,a,h,True,range(h))])%p
    K,free=kernel(core,p);Z=K.shape[1]
    expected_Z=a*(h*h-k)-2*k*(h-1)
    assert Z==expected_Z,(a,nu,Z,expected_Z)
    q=(Z+gamma-1)//gamma;m=h+2*q
    # One block uses local long coordinates [head0,head1,core...].
    local_m=h+2;idx=np.arange(a*local_m*local_m).reshape(a,local_m,local_m)
    ci=idx[:,2:,2:].reshape(-1)
    mask=np.ones(a*local_m*local_m,dtype=bool);mask[ci]=False
    bi=np.flatnonzero(mask);L=len(bi)
    acc=np.zeros((0,Z),dtype=np.int64);trace=[];blocks=[];first_unmarked_nonzero=None
    started=time.monotonic()
    for b in range(q):
        X=invertible(a,p,rng)
        ts=rng.choice(np.arange(1,p),size=a,replace=False)
        ss=rng.choice(np.arange(1,p),size=a,replace=False)
        Y=rng.integers(0,p,(a,h));V=rng.integers(0,p,(a,h))
        points=[(X[:,i],np.concatenate(([1,int(ts[i])],Y[i])),
                 np.concatenate(([1,int(ss[i])],V[i]))) for i in range(a)]
        rows=[row for f in points for row in literal_rows(*f,a,local_m,True,range(local_m))]
        for x,y,z in marks:
            rows.extend(literal_rows(x,np.concatenate(([0,0],y)),np.concatenate(([0,0],z)),
                                     a,local_m,False,range(2)))
        R=np.array(rows,dtype=np.int64)%p
        M=np.concatenate((R[:,bi],(R[:,ci]@K)%p),axis=1)
        E,piv=rref(M,p,L)
        assert len(piv)==L,('border rank failure',a,nu,b,len(piv),L)
        S,spiv=rref(E[L:,L:],p)
        S=S[:len(spiv)]
        assert len(spiv)==min(gamma,Z),('block Schur rank',a,nu,b,len(spiv),gamma)
        if b==0 and coordinate_marks:
            # K is a coordinate basis here. The last slice/core entry is
            # fully unmarked and lies in K; report actual Schur visibility.
            flat=(a-1)*h*h+(h-1)*h+(h-1)
            col=free.index(flat)
            first_unmarked_nonzero=[int(v) for v in S[:,col]]
            assert any(first_unmarked_nonzero)
        new,piv2=rref(np.concatenate((acc,S),axis=0),p)
        acc=new[:len(piv2)]
        trace.append(len(piv2))
        blocks.append(dict(first_basis=X.tolist(),t=ts.tolist(),s=ss.tolist(),
                           y_tails=Y.tolist(),z_tails=V.tolist(),schur_rows=S.tolist()))
        if (b+1)%25==0 or b+1==q:
            print('SCHUR_PROGRESS',a,nu,p,b+1,q,len(piv2),Z,flush=True)
    # The trace is an observation of actual factors. No claim that every
    # intermediate step always adds gamma rows is used in the proof.
    assert len(acc)==Z,('stack did not fill',a,nu,p,len(acc),Z)
    result=dict(a=a,h=h,k=k,nu=nu,gamma=gamma,Z=Z,q=q,m=m,p=p,seed=seed,
                coordinate_marks=coordinate_marks,rank_trace=trace,
                fully_unmarked_first_block=first_unmarked_nonzero,
                critical_count=a*q+k,slack=q*gamma-Z,
                seconds=round(time.monotonic()-started,3),
                marks=[[v.tolist() for v in f] for f in marks],
                core_kernel=K.tolist(),core_free_columns=free,blocks=blocks)
    name=f'a{a}_nu{nu}_p{p}'+('_coordinate' if coordinate_marks else '_generic')
    raw=json.dumps(result,separators=(',',':'))+'\n'
    (OUT/(name+'.json')).write_text(raw)
    summary={j:result[j] for j in ('a','h','k','nu','gamma','Z','q','m','p','seed','coordinate_marks',
                                   'fully_unmarked_first_block','slack','seconds')}
    summary.update(file=name+'.json',sha256=hashlib.sha256(raw.encode()).hexdigest(),rank=len(acc))
    print(json.dumps(summary),flush=True)
    return summary

if __name__=='__main__':
    # Targeted structural checks: gamma=1 and3, k<h andk>h, and both
    # small-core parities. These are finite certificates, not a proof
    # of the arbitrary-a surplus-row theorem.
    result=[]
    for a,nu,coord in [(7,1,True),(9,1,True),(9,3,False),(11,3,False)]:
        result.append(one(a,nu,1009,coord))
    (OUT/'results.json').write_text(json.dumps(result,indent=2)+'\n')
    print('ALL_ACTUAL_SCHUR_CHECKS_PASS',len(result),flush=True)
