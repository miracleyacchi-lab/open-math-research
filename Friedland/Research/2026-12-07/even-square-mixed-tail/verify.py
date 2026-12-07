"""Exact modular replay of the mixed-point square-tail proof (no floating point)."""
import numpy as np

def rref(A,p):
    A=np.array(A,dtype=np.int64).copy()%p; n,m=A.shape; piv=[]; i=0
    for j in range(m):
        k=np.flatnonzero(A[i:,j])
        if not len(k): continue
        k=int(k[0])+i; A[[i,k]]=A[[k,i]]; A[i]=A[i]*pow(int(A[i,j]),-1,p)%p
        v=A[:,j].copy(); v[i]=0; A=(A-v[:,None]*A[i])%p
        piv.append(j); i+=1
        if i==n: break
    return A,piv

def null(A,p):
    R,piv=rref(A,p); f=[j for j in range(R.shape[1]) if j not in piv]; N=np.zeros((R.shape[1],len(f)),dtype=np.int64)
    N[f,np.arange(len(f))]=1
    if piv: N[piv,:]=-R[:len(piv),f]%p
    return N

def rank(A,p):
    A=np.array(A,dtype=np.int64).copy()%p; n,m=A.shape; i=0
    for j in range(m):
        k=np.flatnonzero(A[i:,j])
        if not len(k): continue
        k=int(k[0])+i; A[[i,k]]=A[[k,i]]; A[i,j:]=A[i,j:]*pow(int(A[i,j]),-1,p)%p
        v=A[i+1:,j].copy(); active=np.flatnonzero(v)+i+1
        A[active,j:]=(A[active,j:]-A[active,j,None]*A[i,j:])%p
        i+=1
        if i==n: break
    return i
def inv(A,p):
    n=len(A); R,P=rref(np.concatenate([A,np.eye(n,dtype=np.int64)],axis=1),p)
    assert P==list(range(n)); return R[:,n:]
def extend_basis(A,p):
    n,k=A.shape; out=A.copy()
    assert rank(out,p)==k
    for e in np.eye(n,dtype=np.int64):
        B=np.column_stack([out,e]);
        if rank(B,p)>out.shape[1]: out=B
        if out.shape[1]==n: return out
    raise ValueError('basis')

def core(s,p,rng):
    S=s-1; m=2*s; n=m-S; I=np.eye(m,dtype=np.int64)
    Y=rng.integers(0,p,(s,n,m)); Z=rng.integers(0,p,(s,n,m)); slopes=np.array([rng.choice(p,n,replace=False) for _ in range(s)])
    y0=rng.integers(0,p,m); z0=rng.integers(0,p,m); x0=rng.integers(0,p,(s,2)); N=[]; QY=[]; QZ=[]
    for i in range(s):
        qy=inv(extend_basis(Y[i].T,p),p)[n:]; qz=inv(extend_basis(Z[i].T,p),p)[n:]; QY.append(qy);QZ.append(qz)
        rows=[]
        for j in range(s):
            for t in range(n):
                yz=np.outer(Y[j,t],Z[j,t]); rows.extend([np.stack([yz,0*yz]),np.stack([0*yz,yz])])
                if i==j:
                    x=np.array([1,slopes[i,t]])
                    rows.extend(np.einsum('a,b,c->abc',x,e,Z[j,t]) for e in I)
                    rows.extend(np.einsum('a,b,c->abc',x,Y[j,t],e) for e in I)
        A=np.array(rows).reshape(-1,2*m*m); K=null(A,p); assert K.shape[1]==2*S*S,(s,i,K.shape)
        yz=np.outer(y0,z0); R=np.array([np.stack([yz,0*yz]),np.stack([0*yz,yz])]).reshape(2,-1)@K%p
        assert rank(R,p)==2; K=K@null(R,p)%p
        N.append(K.reshape(2,m,m,-1)); assert np.any(qy@y0%p) and np.any(qz@z0%p)
    return dict(s=s,S=S,m=m,n=n,Y=Y,Z=Z,slopes=slopes,y0=y0,z0=z0,x0=x0,N=N,QY=QY,QZ=QZ)

def ev(N,u,v,p): return np.einsum('abck,b,c->ak',N,u,v,optimize=True)%p

def block(C,k,p,rng,used=None):
    s,S,m=C['s'],C['S'],C['m']; U=rng.integers(0,p,(s,k,m)); V=rng.integers(0,p,(s,k,m)); T=[]
    for i in range(s):
        avail=np.setdiff1d(np.arange(p),C['slopes'][i] if used is None else used[i]); T.append(rng.choice(avail,k,replace=False))
    T=np.array(T); row=[]; col=[]
    for i in range(s):
        N=C['N'][i]; qy=C['QY'][i];qz=C['QZ'][i]; x=C['x0'][i]; d=N.shape[-1];
        w=np.stack([-T[i],np.ones(k,dtype=np.int64)],axis=1)%p; rowB=np.empty((k,S,S),dtype=np.int64); colB=np.empty_like(rowB)
        rowR=np.empty((k,S,d),dtype=np.int64);colR=np.empty_like(rowR); others=[j for j in range(s) if i!=j]
        for t in range(k):
            for e,j in enumerate(others):
                h=(t+j-i)%k; du=(U[j,t]-U[i,t])%p;dv=(V[j,t]-V[i,h])%p
                H=ev(N,du,dv,p); W=np.column_stack([w[t],w[h]]); sol=-inv(W,p)@H%p
                rowB[t,e]=qz@dv%p;rowR[t,e]=sol[0]; colB[h,e]=qy@du%p;colR[h,e]=sol[1]
        yr=[];zr=[]
        for t in range(k):
            R=inv(rowB[t],p)@rowR[t]%p;L=inv(colB[t],p)@colR[t]%p
            yr.append(((x@w[t])*(C['QZ'][i]@C['z0']%p)@R-x@ev(N,U[i,t],C['z0'],p))%p)
            # column t is actual new coordinate (t+i) mod k; reorder below
            zr.append(((x@w[t])*(C['QY'][i]@C['y0']%p)@L-x@ev(N,C['y0'],V[i,t],p))%p)
        row.append(np.array(yr));col.append(np.roll(np.array(zr),i,axis=0))
    return np.concatenate([np.concatenate(row,axis=1),np.concatenate(col,axis=1)],axis=0), (U,V,T)

def dense(C,blocks,p):
    s,m,n=C['s'],C['m'],C['n']; M=m+sum(U.shape[1] for U,V,T in blocks); a=2*s; R=s*(M-s+1)+1
    pts=[]
    for i in range(s):
        for t in range(n):
            x=np.zeros(a,dtype=np.int64);x[2*i:2*i+2]=[1,C['slopes'][i,t]];y=np.zeros(M,dtype=np.int64);z=y.copy();y[:m]=C['Y'][i,t];z[:m]=C['Z'][i,t];pts.append((x,y,z))
    off=m
    for U,V,T in blocks:
        k=U.shape[1]
        for i in range(s):
            for t in range(k):
                x=np.zeros(a,dtype=np.int64);x[2*i:2*i+2]=[1,T[i,t]];y=np.zeros(M,dtype=np.int64);z=y.copy();y[:m]=U[i,t];z[:m]=V[i,t];y[off+t]=1;z[off+(t+i)%k]=1;pts.append((x,y,z))
        off+=k
    y=np.zeros(M,dtype=np.int64);z=y.copy();y[:m]=C['y0'];z[:m]=C['z0'];pts.append((C['x0'].flatten(),y,z));assert len(pts)==R
    rows=[];A=np.eye(a,dtype=np.int64);B=np.eye(M,dtype=np.int64)
    for x,y,z in pts:
        rows.extend(np.einsum('a,b,c->abc',u,y,z) for u in A)
        rows.extend(np.einsum('a,b,c->abc',x,v,z) for v in B)
        rows.extend(np.einsum('a,b,c->abc',x,y,w) for w in B)
    return rank(np.array(rows).reshape(-1,a*M*M),p),a*M*M,M,R

def main():
    for p in (1009,1013):
        for s in (3,4,5,6):
            rng=np.random.default_rng(20261207+s); C=core(s,p,rng); D=2*s*((s-1)**2-1); A=np.zeros((0,D),dtype=np.int64);blocks=[]; failures=0; used=[list(v) for v in C['slopes']]
            for j in range(D):
                k=s+(j%2)
                for attempt in range(50):
                    try: B,params=block(C,k,p,rng,used);break
                    except AssertionError: failures+=1
                else: raise RuntimeError('singular block retry limit')
                A=np.vstack([A,B]);blocks.append(params); [used[i].extend(params[2][i]) for i in range(s)]; rr=rank(A,p)
                if rr==D: break
            assert rr==D
            print(f'p={p} s={s} core_residual={D} blocks={len(blocks)} reduced_rank={rr}/{D} singular_block_retries={failures}',flush=True)
            if s==3 and p==1009:
                result=dense(C,blocks,p);print('literal full tangent',result,flush=True);assert result[0]==result[1]
    print('PASS')
if __name__=='__main__':main()
