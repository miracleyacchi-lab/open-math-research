#!/usr/bin/env python3
"""Witness generation for the Gale period groups used by g01 (GridSpan 5 18 30 53).

Only witnesses are produced here; Lean checks every identity modulo 251 in the
kernel (ClaudeGaleFrame.localOK / galeOK) and lifts the result to C.
Output: gale_cert_13x30.json (seed 11), gale_cert_10x23.json (seed 12).
Fields: x (53x5), y (53x18), G (k x n) with entries in [0,16);
U[t] (90x76) and P[t] (90x16) with U[t] L_t + P[t] S_t = I mod 251;
SEL[t] (16 free positions, code j*5+i); rows (n*16 selected Gale rows, code r*90+j*5+i);
W ((n*16) x (n*16)) with W * Ghat[rows] = I mod 251.
"""
import numpy as np, json
P=251
def rref(M):
    M=M.copy()%P; n,m=M.shape; r=0; piv=[]
    for c in range(m):
        if r==n: break
        nz=np.nonzero(M[r:,c])[0]
        if len(nz)==0: continue
        k=r+nz[0]
        if k!=r: M[[r,k]]=M[[k,r]]
        M[r]=(M[r]*pow(int(M[r,c]),P-2,P))%P
        rows=np.nonzero(M[:,c])[0]; rows=rows[rows!=r]
        if len(rows): M[rows]=(M[rows]-np.outer(M[rows,c],M[r]))%P
        piv.append(c); r+=1
    return M,piv
def inv(M):
    n=M.shape[0]
    R,piv=rref(np.hstack([M%P,np.eye(n,dtype=np.int64)]))
    assert piv[:n]==list(range(n)), "singular"
    return R[:,n:]
def indep_rows(M):
    _,piv=rref(M.T.copy())
    return piv
a,b,r=5,18,53
def build(seed,k,n):
    rng=np.random.default_rng(seed)
    x=rng.integers(0,16,(r,a)); y=rng.integers(0,16,(r,b)); G=rng.integers(0,16,(k,n))
    pos=[(j,i) for j in range(b) for i in range(a)]
    U=[];Pm=[];SEL=[]
    for t in range(n):
        L=np.zeros((r+a+b,a*b),dtype=np.int64)
        for q in range(r):
            for c,(j,i) in enumerate(pos): L[q,c]=y[q,j]*x[q,i]
        for i0 in range(a):
            for c,(j,i) in enumerate(pos):
                if i==i0: L[r+i0,c]=y[t,j]
        for j0 in range(b):
            for c,(j,i) in enumerate(pos):
                if j==j0: L[r+a+j0,c]=x[t,i]
        R,piv=rref(L)
        free=[c for c in range(a*b) if c not in piv]
        assert len(piv)==74 and len(free)==16
        Pt=np.zeros((a*b,16),dtype=np.int64)
        for f,fc in enumerate(free):
            Pt[fc,f]=1
            for ii,pc in enumerate(piv): Pt[pc,f]=(-R[ii,fc])%P
        S=np.zeros((16,a*b),dtype=np.int64)
        for f,fc in enumerate(free): S[f,fc]=1
        T=(np.eye(a*b,dtype=np.int64)-Pt@S)%P
        rows=indep_rows(L); Li=inv(L[rows][:,piv])
        Ut=np.zeros((a*b,r+a+b),dtype=np.int64); Ut[:,rows]=(T[:,piv]@Li)%P
        assert not (((Ut@L)+(Pt@S)-np.eye(a*b,dtype=np.int64))%P).any()
        U.append(Ut);Pm.append(Pt);SEL.append(free)
    Gh=np.zeros((k*a*b,n*16),dtype=np.int64)
    for rr in range(k):
        for c in range(a*b):
            for t in range(n):
                Gh[rr*a*b+c,t*16:(t+1)*16]=G[rr,t]*Pm[t][c]
    Gh%=P
    rows=indep_rows(Gh); assert len(rows)==n*16
    W=inv(Gh[rows])
    return dict(x=x,y=y,G=G,U=U,P=Pm,SEL=SEL,rows=rows,W=W)
def save(C,name):
    d={k:(v.tolist() if isinstance(v,np.ndarray) else [u.tolist() if isinstance(u,np.ndarray) else u for u in v] if isinstance(v,list) else v) for k,v in C.items()}
    open(name,'w').write(json.dumps(d))
if __name__=="__main__":
    save(build(11,13,30),'gale_cert_13x30.json')
    save(build(12,10,23),'gale_cert_10x23.json')
