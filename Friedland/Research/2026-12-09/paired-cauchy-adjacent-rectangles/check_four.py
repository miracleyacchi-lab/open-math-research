"""Fixed four-slice Cauchy-pair certificate; exact rational and modular checks."""
import numpy as np
import sympy as sp
from math import lcm
from check import null,rank,row
A=4
Y=np.array([[1,0],[0,1],[1,1],[1,2]],dtype=np.int64)
YM=np.array([1,3],dtype=np.int64)
XM=np.array([2,3,5,7],dtype=np.int64)
ZM=np.array([1,0,0],dtype=np.int64)
s=[1,2,3,4];t=[5,6,7,8]
WA=np.array([[1,i] for i in t],dtype=np.int64)
WB=np.array([[1,i] for i in s],dtype=np.int64)
D=lcm(*(i+j for i in s for j in t));M=np.array([[D//(i+j) for j in t] for i in s],dtype=np.int64)
rng=np.random.default_rng(2026120904)
XA=np.eye(A,dtype=np.int64);XB=M
TA=rng.integers(0,29,(A,A-1),dtype=np.int64)
TB=rng.integers(0,29,(A,A-1),dtype=np.int64)
VB=rng.integers(0,29,(A,A),dtype=np.int64)
XS=rng.integers(0,29,(A,A),dtype=np.int64)
TS=rng.integers(0,29,(A,A-1),dtype=np.int64)

def local(X,T,W):
    Z=np.concatenate([T,W],axis=1);z0=np.r_[ZM,[0,0]]
    E=np.eye(A,dtype=np.int64);E2=np.eye(2,dtype=np.int64);EC=np.eye(A+1,dtype=np.int64)
    L=[]
    for x,y,z in zip(X,Y,Z):
        L.extend(row(u,y,z) for u in E)
        L.extend(row(x,v,z) for v in E2)
        L.extend(row(x,y,w) for w in EC)
    L.extend(row(XM,v,z0) for v in E2)
    return np.stack(L)

def cross(X,V,W):
    E2=np.eye(2,dtype=np.int64)
    L=[row(x,y,w) for x,y in zip(X,Y) for w in E2]
    L.extend(row(v,y,w) for v,w in zip(V,W) for y in E2)
    return np.stack(L)

def rhs(F,V,T,p):
    E2=np.eye(2,dtype=np.int64);L=np.stack([row(v,y,t) for v,t in zip(V,T) for y in E2])
    return np.r_[np.zeros(2*A,dtype=np.int64),-L@F[:,:,:A-1].ravel()]%p

def evalC(F):return np.einsum('i,j,ijk->k',XM,YM,F)
def evalA(F):return np.einsum('j,k,ijk->i',YM,np.r_[ZM,[0,0]],F)

def verify(p):
    lines=[]
    for name,X,T,W in [('A',XA,TA,WA),('B',XB,TB,WB),('S',XS,TS,WA)]:
        L=local(X,T,W);N=null(L,p)
        print('local',p,name,L.shape,2*A*(A+1)-N.shape[1],flush=True)
        assert N.shape==(2*A*(A+1),A-2)
        F=[N[:,i].reshape(A,2,A+1) for i in range(A-2)];lines.append(F)
    for name,X,V,T,W,F,dX,dV in [('A<-B',XA,XB,TB,WB,lines[0],np.zeros((A,A),dtype=np.int64),VB),('B<-A',XB,XA,TA,WA,lines[1],VB,np.zeros((A,A),dtype=np.int64))]:
        H=cross(X,V,W);Hd=cross(dX,dV,W);N=null(H,p);L=null(H.T,p)
        assert N.shape==(4*A,A-2) and L.shape==(4*A,A-2)
        der=L.T@Hd@N%p;ob=L.T@np.stack([rhs(f,V,T,p) for f in F],axis=1)%p
        out=np.stack([evalC(N[:,i].reshape(A,2,2)) for i in range(A-2)],axis=1)%p
        print('pole',p,name,4*A-(A-2),'der',der.tolist(),'obstruction',ob.tolist(),'evaluation',out.tolist(),flush=True)
        assert all(rank(x,p)==A-2 for x in [der,ob,out])
    R=np.stack([evalA(f) for f in lines[2]],axis=1)%p
    print('singleton A-arm',p,rank(R,p),R.tolist(),flush=True);assert rank(R,p)==A-2
    # all combinations of external projection types, independent bases
    for name,W in [('A',WA),('B',WB)]:
        for X,V in [(XA,XS),(XS,XA)]:
            rr=rank(cross(X,V,W),p);print('independent cross',p,name,rr,flush=True);assert rr==4*A
if __name__=='__main__':
    print('D',D,'M',M.tolist(),'TA',TA.tolist(),'TB',TB.tolist(),'VB',VB.tolist(),'XS',XS.tolist(),'TS',TS.tolist(),flush=True)
    assert sp.Matrix(M.tolist()).det()!=0
    for H in [cross(XA,XB,WB),cross(XB,XA,WA)]:
        rk=sp.Matrix(H.tolist()).rank();print('rational cross rank',rk,flush=True);assert rk==14
    for p in (1009,1013):verify(p)
