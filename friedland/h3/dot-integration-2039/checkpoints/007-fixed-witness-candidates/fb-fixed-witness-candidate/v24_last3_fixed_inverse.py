#!/usr/bin/env python3
"""Produce fixed modular inverse data using the already frozen pivot ledger.
No rank search: every selected submatrix and index comes from original.json.
Rebuilds true local arrays and verifies each inverse identity before saving.
"""
import json,hashlib,pathlib
import numpy as np
from v24_last3 import P,LCG,marks
BASE=pathlib.Path(__file__).resolve().parent
LEDGER=BASE/'v24_last3_original.json'
assert hashlib.sha256(LEDGER.read_bytes()).hexdigest()=="fbb98e75321760263c14ddcbe185b82a8ee16e3041beec1d52339dd483ab3858"
def inverse(a):
    a=np.asarray(a,dtype=np.int64)%P
    n,m=a.shape;assert n==m
    if n==0:return np.empty((0,0),np.int64)
    x=np.concatenate([a,np.eye(n,dtype=np.int64)],axis=1)
    for k in range(n):
        nz=np.nonzero(x[k:,k])[0];assert len(nz),('frozen singular chart',k,n)
        j=k+int(nz[0]);x[[k,j]]=x[[j,k]]
        x[k]=(x[k]*pow(int(x[k,k]),-1,P))%P
        idx=np.nonzero(x[:,k])[0];idx=idx[idx!=k]
        x[idx]=(x[idx]-x[idx,k,None]*x[k])%P
    assert np.array_equal(x[:,:n],np.eye(n,dtype=np.int64))
    inv=x[:,n:]; assert np.array_equal((a@inv)%P,np.eye(n,dtype=np.int64))
    assert np.array_equal((inv@a)%P,np.eye(n,dtype=np.int64))
    return inv
def complement(n,idx):return [i for i in range(n)if i not in idx]
def kernel_rows(A,piv,inv):
    n,m=A.shape;assert len(piv)==n
    free=complement(m,piv);K=np.zeros((m-n,m),np.int64)
    K[np.arange(m-n),free]=1
    K[:,piv]=-(inv@A[:,free]).T%P
    assert not np.any((A@K.T)%P)
    return K
D={}
for z,cert in enumerate(json.loads(LEDGER.read_text())['results']):
    a=cert['a']; st=tuple(cert['sender']);rt=tuple(cert['receiver'])
    n,H,s=st;m,G,t=rt;d=cert['d'];same=cert['same']
    gen=LCG(cert['seed']);cp=0 if same else 1
    xs,ys,A,As=marks(a,st,gen,0)
    xr,yr,Ar,B=(xs,ys,A,As)if same else marks(a,rt,gen,cp)
    ps=cert['sender_radial_pivots'];pt=cert['receiver_radial_pivots']
    invAs=inverse(As[:,ps]);invB=inverse(B[:,pt]);F=kernel_rows(B,pt,invB)
    free=[i*n+j for i in range(6,a)for j in range(s,n)]
    A0=A[:,free];p0=cert['free_pivot_rows']
    invA0=inverse(A0[p0,:]);J=kernel_rows(A0.T,p0,invA0.T)
    assert J.shape==(d,len(A)) and F.shape==(G, a*m)
    JA=J@A%P
    rows=[]
    for l in range(len(A)):
        for u in range(m):rows.append(np.kron(J[:,l],F[:,u::m]@xs[l]%P)%P)
        if same:
            for w in range(a):rows.append(np.kron(J[:,l],F[:,w*m:(w+1)*m]@ys[l]%P)%P)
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
    piv=cert['rank_selected_rows'];assert len(piv)==d*G
    M0=M[piv,:];Minv=inverse(M0)
    # Row vectors of M0 correspond to real correction columns; M0^T Minv^T=I.
    for name,mat in [('xs',xs),('ys',ys),('xr',xr),('yr',yr),
                     ('invAs',invAs),('invB',invB),('invA0',invA0),
                     ('J',J),('F',F),('M0',M0),('Minv',Minv)]:
        assert np.all((mat>=0)&(mat<P))
        D[f'{z:02d}_{name}']=np.asarray(mat,dtype=np.int16)
    print('PASS',z,a,st,rt,same,'local inverse',M0.shape,'raw integer correction rows',M.shape[0],flush=True)
target=BASE/'v24_last3_fixed_inverse.npz'
np.savez_compressed(target,**D)
print('PASS',len(D),'arrays',target.name,hashlib.sha256(target.read_bytes()).hexdigest())
