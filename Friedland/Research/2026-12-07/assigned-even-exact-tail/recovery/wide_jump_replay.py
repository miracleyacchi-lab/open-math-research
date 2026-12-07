"""Actual compressed paired width-(d^3+1) border for the missing even parity seed.
Every coefficient is from actual factors, after an invertible head basis/shear.
"""
import numpy as np
from numba import njit
def R(a,m): return (a*m*m+a+2*m-3)//(a+2*m-2)

@njit(cache=True)
def eliminate(A,p,inv):
    A=A.copy()%p
    rows,cols=A.shape;r=0;piv=np.empty(min(rows,cols),np.int64)
    for j in range(cols):
        if r==rows:break
        i=r
        while i<rows and A[i,j]==0:i+=1
        if i==rows:continue
        if i!=r:
            for k in range(j,cols):A[i,k],A[r,k]=A[r,k],A[i,k]
        x=inv[A[r,j]]
        for k in range(j,cols):A[r,k]=A[r,k]*x%p
        for i in range(r+1,rows):
            x=A[i,j]
            if x:
                A[i,j]=0
                for k in range(j+1,cols):A[i,k]=(A[i,k]+(p-x)*A[r,k])%p
        piv[r]=j;r+=1
    return A,piv[:r]

@njit(cache=True)
def null_from_echelon(A,piv,p):
    n=A.shape[1];r=len(piv);mask=np.zeros(n,np.int64)
    for j in piv:mask[j]=1
    free=np.empty(n-r,np.int64);i=0
    for j in range(n):
        if mask[j]==0:free[i]=j;i+=1
    N=np.zeros((n,len(free)),np.int64)
    for k in range(len(free)):N[free[k],k]=1
    for i in range(r-1,-1,-1):
        j=piv[i]
        for k in range(len(free)):
            val=0
            for t in range(j+1,n):val=(val+A[i,t]*N[t,k])%p
            N[j,k]=(-val)%p
    return N

def rank(A,p,inv):return len(eliminate(A,p,inv)[1])
def null(A,p,inv):
    M,J=eliminate(A,p,inv);N=null_from_echelon(M,J,p)
    assert not np.any(A@N%p)
    return N,len(J)

def inverse(A,p,inv):
    n=len(A);B,J=eliminate(np.c_[A,np.eye(n,dtype=np.int64)],p,inv)
    if len(J)<n or not np.array_equal(J,np.arange(n)):return None
    # triangular backward substitution in the appended right-hand side
    C=B[:,n:].copy()
    for i in range(n-1,-1,-1):
        C[i]=(C[i]-B[i,i+1:n]@C[i+1:n])%p
    assert np.array_equal(A@C%p,np.eye(n,dtype=np.int64))
    return C

def matrices(d,p,seed,m,h):
    s=d+1;a=2*s;r=R(a,m);l=R(a,m+h)-r;K=s*h-l
    assert m>=a and h>=3 and 1<=K<=s
    counts=[h]*(s-K)+[h-1]*K;private=[m-d]*(s-K)+[m-d+1]*K
    shared=r-sum(private)
    assert shared>=1 and sum(counts)==l and 2*h*shared>=2*K*(m+d)
    inv=np.zeros(p,dtype=np.int64)
    for i in range(1,p):inv[i]=pow(i,-1,p)
    rng=np.random.default_rng(seed)
    Y=[];Z=[];basis=[];slopes=[]
    for i,n in enumerate(counts):
        heads=[];inverses=[]
        for _ in range(2):
            while True:
                B=rng.integers(p,size=(h,h),dtype=np.int64);Bi=inverse(B,p,inv)
                if Bi is not None:break
            heads.append(B);inverses.append(Bi)
        yy=rng.integers(p,size=(m,n),dtype=np.int64);zz=rng.integers(p,size=(m,n),dtype=np.int64)
        Y.append(np.concatenate([heads[0][:,:n],yy],axis=0));Z.append(np.concatenate([heads[1][:,:n],zz],axis=0))
        basis.append((inverses[0],inverses[1],yy,zz))
        slopes.append(rng.choice(p,size=n+private[i]+shared,replace=False))
    ylast=rng.integers(p,size=(shared,m),dtype=np.int64);zlast=rng.integers(p,size=(shared,m),dtype=np.int64)
    allY=np.concatenate(Y,axis=1);allZ=np.concatenate(Z,axis=1);beg=np.cumsum([0]+counts)
    Es=[];info=[]
    for i,n in enumerate(counts):
        k=private[i];t=slopes[i];Bi,Ci,Ytail,Ztail=basis[i]
        cols=np.r_[np.arange(beg[i]),np.arange(beg[i+1],l)]
        yhead=Bi@allY[:h,cols]%p;zhead=Ci@allZ[:h,cols]%p
        yy=np.concatenate([yhead,(allY[h:,cols]-Ytail@yhead[:n])%p],axis=0)
        zz=np.concatenate([zhead,(allZ[h:,cols]-Ztail@zhead[:n])%p],axis=0)
        cells=[];ws=[]
        def add(j,k,w):cells.append((j,k));ws.append(w)
        for j in range(n):
            w=(-int(t[j]),1)
            for u in range(k,m):add(j,h+u,w);add(h+u,j,w)
        if n==h-1:
            star=h-1
            for j in range(n):
                w=(-int(t[j]),1);add(j,star,w);add(star,j,w)
            for w in ((1,0),(0,1)):add(star,star,w)
            for u in range(m):
                ww=[(-int(t[n+u]),1)] if u<k else [(1,0),(0,1)]
                for w in ww:add(star,h+u,w);add(h+u,star,w)
        ij=np.array(cells,dtype=np.int64);w=np.array(ws,dtype=np.int64)%p;Nvar=len(ij)
        want=2*K if n==h else 2*(m+K-1)
        assert Nvar-2*(l-n)==want
        val=(yy[ij[:,0]].T*zz[ij[:,1]].T)%p
        H=np.stack((val*w[:,0],val*w[:,1]),axis=1).reshape(2*(l-n),Nvar)%p
        E=np.zeros((2*h*shared,Nvar),dtype=np.int64)
        # E outputs must be expressed in the COMMON, not pair-specific, head coordinates.
        # Since the head coordinates transform by Bi and Ci, pull back the linear functionals.
        for z in range(shared):
            coeff=(w[:,0]+int(t[n+k+z])*w[:,1])%p
            for j,(row,col) in enumerate(ij):
                if row<h<=col:E[2*h*z:2*h*z+h,j]=coeff[j]*int(zlast[z,col-h])*Bi[row,:]%p
                if col<h<=row:E[2*h*z+h:2*h*(z+1),j]=coeff[j]*int(ylast[z,row-h])*Ci[col,:]%p
        N,rk=null(H,p,inv)
        if rk!=H.shape[0]:return None,('local',i,rk,H.shape)
        B=E@N%p
        if rank(B,p,inv)!=want:return None,('eval',i,want)
        Es.append(B);info.append((Nvar,rk,want))
    J=np.concatenate(Es,axis=1)
    assert J.shape==(2*h*shared,2*K*(m+d))
    rr=rank(J,p,inv)
    return rr,(a,m,m+h,r,l,h,K,shared,J.shape,info)

def main():
    import sys
    cases=[tuple(map(int,x.split(','))) for x in sys.argv[1:]] or [(4,12,65),(5,20,126),(4,16,20),(4,16,21)]
    for d,m,h in cases:
        for p in (1009,1013):
            for seed in range(7031,7041):
                rr,info=matrices(d,p,seed,m,h)
                print('WIDE_JUMP_GENERAL',d,m,h,p,seed,rr,info,flush=True)
                if rr==2*(d+1)*h*(m+d)-2*(R(2*(d+1),m+h)-R(2*(d+1),m))*(m+d):break
            else:raise RuntimeError(('no certificate',d,m,h,p))
    print('ALL_WIDE_JUMP_GENERAL_CERTIFICATES',len(cases)*2,flush=True)
if __name__=='__main__':main()
