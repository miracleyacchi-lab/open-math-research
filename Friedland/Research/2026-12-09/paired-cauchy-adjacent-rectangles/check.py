"""Exact certificate for 3 x b x (b+2), b even, by paired Cauchy poles."""
import numpy as np
from math import lcm
import sympy as sp

Y=np.array([[1,0],[0,1],[1,1]],dtype=np.int64)
W=np.array([[1,0],[0,1],[1,1]],dtype=np.int64)
YM=np.array([1,2],dtype=np.int64)
XM=np.array([2,3,5],dtype=np.int64)
ZM=np.array([1,0],dtype=np.int64)
s=[1,2,3]; t=[4,6,9]
D=lcm(*(i+j for i in s for j in t))
M=np.array([[D//(i+j) for j in t] for i in s],dtype=np.int64)
# Fix factors and velocities independently of prime.
rng=np.random.default_rng(2026120903)
XA=np.eye(3,dtype=np.int64)
XB=M
TA=rng.integers(0,19,(3,2),dtype=np.int64)
TB=rng.integers(0,19,(3,2),dtype=np.int64)
TB[2,1]+=1 # initial z0 lay in own span (det zero); repair by explicit independent coordinate
VB=rng.integers(0,19,(3,3),dtype=np.int64)
XS=np.array([[1,2,4],[3,1,7],[2,5,3]],dtype=np.int64)
TS=rng.integers(0,19,(3,2),dtype=np.int64)

def rref(A,p):
    A=np.array(A,dtype=np.int64)%p; m,n=A.shape;k=0; piv=[]
    for j in range(n):
        ii=np.flatnonzero(A[k:,j])
        if len(ii)==0:continue
        i=k+int(ii[0]);A[[k,i]]=A[[i,k]]
        A[k]=A[k]*pow(int(A[k,j]),-1,p)%p
        v=A[:,j].copy();v[k]=0
        A=(A-v[:,None]*A[k])%p
        piv.append(j);k+=1
        if k==m:break
    return A,piv

def rank(A,p):return len(rref(A,p)[1])
def null(A,p):
    E,P=rref(A,p);n=A.shape[1];Q=[j for j in range(n) if j not in P];N=np.zeros((n,len(Q)),dtype=np.int64)
    N[Q,range(len(Q))]=1
    N[P,:]=-E[:len(P),Q]%p
    assert not np.any(A@N%p)
    return N

def row(x,y,z):return np.einsum('i,j,k->ijk',x,y,z).ravel()

def local(X,T):
    Z=np.concatenate([T,W],axis=1);z0=np.r_[ZM,[0,0]]
    E3=np.eye(3,dtype=np.int64);E2=np.eye(2,dtype=np.int64);E4=np.eye(4,dtype=np.int64)
    L=[]
    for x,y,z in zip(X,Y,Z):
        L.extend(row(u,y,z) for u in E3)
        L.extend(row(x,v,z) for v in E2)
        L.extend(row(x,y,w) for w in E4)
    L.extend(row(XM,v,z0) for v in E2)
    return np.stack(L)

def cross(X,V):
    """Rows: own C arms, then external B arms. Unknown is a 3x2x2 block."""
    E2=np.eye(2,dtype=np.int64)
    L=[row(x,y,w) for x,y in zip(X,Y) for w in E2]
    L.extend(row(v,y,w) for v,w in zip(V,W) for y in E2)
    return np.stack(L)

def rhs(F,V,T,p):
    E2=np.eye(2,dtype=np.int64);L=np.stack([row(v,y,t) for v,t in zip(V,T) for y in E2])
    return np.r_[np.zeros(6,dtype=np.int64),-L@F[:,:,:2].ravel()]%p

def evaluation(F):return np.einsum('i,j,ijk->k',XM,YM,F)

def check(p):
    lines=[]
    for name,X,T in [('A',XA,TA),('B',XB,TB),('S',XS,TS)]:
        L=local(X,T);N=null(L,p)
        print('local',p,name,L.shape,24-N.shape[1],flush=True)
        assert N.shape==(24,1)
        F=N[:,0].reshape(3,2,4);lines.append(F)
    for name,X,V,T,F,dX,dV in [('A<-B',XA,XB,TB,lines[0],np.zeros((3,3),dtype=np.int64),VB),('B<-A',XB,XA,TA,lines[1],VB,np.zeros((3,3),dtype=np.int64))]:
        H=cross(X,V);Hd=cross(dX,dV);N=null(H,p);L=null(H.T,p)
        assert N.shape==(12,1) and L.shape==(12,1)
        k=N[:,0];ell=L[:,0]
        der=int(ell@Hd@k%p);ob=int(ell@rhs(F,V,T,p)%p)
        out=evaluation(k.reshape(3,2,2))%p
        print('pole',p,name,11,'der',der,'obstruction',ob,'evaluation',out.tolist(),flush=True)
        assert der and ob and np.any(out)
    e=np.einsum('j,k,ijk->i',YM,np.r_[ZM,[0,0]],lines[2])%p
    print('singleton A-arm receiver',p,e.tolist(),flush=True);assert np.any(e)
    for X,V in [(XA,XS),(XS,XA),(XB,XS),(XS,XB)]:
        rr=rank(cross(X,V),p);print('independent cross',p,rr,flush=True);assert rr==12

if __name__=='__main__':
    print('D',D,'M',M.tolist(),'TA',TA.tolist(),'TB',TB.tolist(),'VB',VB.tolist(),'TS',TS.tolist(),flush=True)
    B=sp.Matrix(M.tolist());C=B.inv();assert B.det()!=0
    for name,F in [('M',B),('M_inverse',C)]:
        assert all(v!=0 for v in F); R=F.applyfunc(lambda v:1/v);assert R.rank()==2
        print('rational reciprocal rank',name,R.rank(),flush=True)
    for p in (1009,1013):check(p)
