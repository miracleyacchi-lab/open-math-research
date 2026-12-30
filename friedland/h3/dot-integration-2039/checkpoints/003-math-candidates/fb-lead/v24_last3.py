#!/usr/bin/env python3
"""Fixed original V24 §V.4 (2039 source) local witnesses for ONLY last3.
No random search. GF(1009), literal LCG from paper. Exact rref in int64 (safe).
Rows are actual projected velocity classes, not arbitrary matrices.
"""
import numpy as np
from itertools import product
from pathlib import Path
import hashlib,json
P=1009
CASES=[(25,25,173,125,452,28),(25,25,174,124,451,28),(27,27,184,154,545,29)]
def types(a,b,e,c,r,h):
    q,v=divmod(e-6*h,b-24)
    return [(4,h,1)]*6+[(1,q,0)]*(b-24-v)+[(1,q+1,0)]*v
def LCG(seed):
    while True:
        seed=(48271*seed)%2147483647
        yield seed%P
def rref(arr):
    x=np.array(arr,dtype=np.int64,copy=True)%P
    n,m=x.shape; ids=list(range(n)); piv=[]; k=0
    for j in range(m):
        if k==n:break
        nz=np.nonzero(x[k:,j])[0]
        if not len(nz):continue
        z=k+int(nz[0]);ids[k],ids[z]=ids[z],ids[k]
        x[[k,z]]=x[[z,k]]
        x[k]=(x[k]*pow(int(x[k,j]),-1,P))%P
        idx=np.nonzero(x[:,j])[0]
        idx=idx[idx!=k]
        x[idx]=(x[idx]-x[idx,j,None]*x[k])%P
        piv.append(j);k+=1
    return x,piv,ids[:k]
def null(a):
    r,pivs,ids=rref(a)
    m=a.shape[1];fs=[i for i in range(m)if i not in pivs]
    result=np.zeros((len(fs),m),np.int64)
    for k,j in enumerate(fs):
        result[k,j]=1
        result[k,pivs]=-r[:len(pivs),j]%P
    assert not np.any((a@result.T)%P)
    return result,pivs,ids
def marks(a,typ,gen,row,coord=False):
    n,H,s=typ; num=a*n-H-s
    x=[];y=[]
    if coord:
        for i in range(6,a):
            for j in range(s,n):
                xx=np.zeros(a,np.int64);xx[i]=1;yy=np.zeros(n,np.int64);yy[j]=1
                x.append(xx);y.append(yy)
    while len(x)<num:
        x.append([next(gen)for _ in range(a)])
        y.append([next(gen)for _ in range(n)])
    x=np.array(x,np.int64);y=np.array(y,np.int64)
    mat=(x[:,:,None]*y[:,None,:]).reshape(num,a*n)%P
    if s:
        m=np.zeros(a*n,np.int64);m[row*n]=1
        full=np.concatenate([mat,m[None,:]],axis=0)
    else:full=mat
    return x,y,mat,full
def test(a,st,rt,same,coord=False):
    n,H,s=st;m,G,t=rt;seed=4 if a==25 and st==(4,28,1) and m==1 and 2<=G<=6 else 1
    g=LCG(seed)
    xs,ys,A,As=marks(a,st,g,0,coord)
    cp=0 if same else 1
    xr,yr,Ar,At=(xs,ys,A,As)if same else marks(a,rt,g,cp,coord)
    Ns,ps,is_=null(As); F,pt,it=null(At)
    assert len(Ns)==H and len(F)==G
    free=[i*n+j for i in range(6,a)for j in range(s,n)]
    A0=A[:,free];J,p0,i0=null(A0.T)
    d=6*n-H+s*(a-7)
    assert len(J)==d
    JA=J@A%P
    rows=[]
    for l in range(len(A)):
        for u in range(m):
            v=F[:,u::m]@xs[l]%P
            rows.append(np.kron(J[:,l],v)%P)
        if same:
            for w in range(a):
                v=F[:,w*m:(w+1)*m]@ys[l]%P
                rows.append(np.kron(J[:,l],v)%P)
    for i in range(a):
        for j in range(n):
            v=i if i<6 and j>=s else 0 if s and i>=6 and j==0 else None
            if v is None:continue
            q=JA[:,i*n+j]
            for u in range(m):rows.append(np.kron(q,F[:,v*m+u])%P)
            if t and v==cp:
                for w in range(a):
                    if w!=v:rows.append(np.kron(q,F[:,w*m])%P)
    M=np.array(rows,np.int64).reshape(len(rows),d*G)
    _,pm,im=rref(M)
    result=dict(a=a,sender=st,receiver=rt,same=same,seed=seed,coordinate_free=coord,
        sender_radial_rows=len(As),sender_radial_pivots=ps,receiver_radial_rows=len(At),receiver_radial_pivots=pt,
        free_columns=len(free),free_pivot_rows=p0,free_pivot_columns=i0,
        d=d,rows=len(M),columns=d*G,rank=len(pm),rank_selected_rows=im)
    assert len(pm)==d*G,(st,rt,same,len(pm),d*G)
    return result
if __name__=='__main__':
    import sys
    coord='--coordinate-free' in sys.argv
    tested=set();results=[]
    for case in CASES:
        a,b,e,c,r,h=case;ls=types(*case)
        assert sum(z[0] for z in ls)==b and sum(z[1] for z in ls)==e and sum(z[2] for z in ls)==6
        assert sum(a*z[0]-z[1] for z in ls)==r
        for i,j in product(range(len(ls)),repeat=2):
            key=(a,ls[i],ls[j],i==j)
            if key in tested:continue
            tested.add(key)
            x=test(*key,coord=coord);results.append(x)
            print(key,'rank',x['rank'],'/',x['columns'],'rows',x['rows'],flush=True)
    name='v24_last3_coordinate.json' if coord else 'v24_last3_original.json'
    data=json.dumps({'modulus':P,'cases':CASES,'results':results},indent=2)+'\n'
    Path(__file__).with_name(name).write_text(data)
    print('PASS',len(results),name,hashlib.sha256(data.encode()).hexdigest())
