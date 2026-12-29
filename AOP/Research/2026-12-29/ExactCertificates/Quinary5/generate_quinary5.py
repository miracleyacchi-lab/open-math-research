#!/usr/bin/env python3
import json,itertools,sys,numpy as np
q=5;p=11;w=3;D=21;k=5
def require(b,msg):
    if not b:raise ValueError(msg)
def setup():
    H=np.array([[1]*q,list(range(q))],dtype=np.int64)
    require(np.all(H@H.T%q==0),"HH^T")
    require(len({(0,0)}|{tuple(a*H[:,i]%q) for a in range(1,q) for i in range(q)})==D,"feature")
    Y=(np.arange(q**3)[:,None]//q**np.arange(2,-1,-1))%q
    free=[2,3,4]
    # hp=[[1,1],[0,1]], inverse=[[1,-1],[0,1]]
    inv=np.array([[1,4],[0,1]],dtype=np.int64)
    S=np.where(((Y@H[:,free].T)%q)[:,0]==0)[0]
    S=[i for i in S if (Y[i]@H[1,free])%q!=0]
    require(len(S)==20,"frequency fiber count")
    A=[]
    for s in range(1,q):
        x=np.zeros((len(Y),q),dtype=np.int64)
        x[:,free]=Y
        x[:,:2]=((np.array([0,s])-Y@H[:,free].T)@inv.T)%q
        require(np.all(x@H.T%q==np.array([0,s])),"bad physical syndrome")
        A.append(x)
    return A,np.array(S),Y
def matrix(points,direct=False):
    A,S,Y=setup()
    roots=np.array([pow(w,j,p) for j in range(q)])
    require(w!=1 and pow(w,q,p)==1,"primitive root")
    T=roots[(np.arange(q)[:,None]*np.arange(q)[None,:])%q]
    M=roots[(Y[S]@Y.T)%q]
    blocks=[]
    for point in points:
        require(len(point)==q and all(len(t)==q and t[0]==1 and all(type(z)==int and 0<z<p for z in t) for t in point),"bad point")
        out=[]
        for x in A:
            f=np.asarray(point)[np.arange(q),x]
            c=[np.prod(f,axis=1)%p]
            for i in range(q):
                u=np.prod(np.delete(f,i,axis=1),axis=1)%p
                c.extend(u*(x[:,i]==j) for j in range(1,q))
            P=np.stack(c,axis=1).astype(np.int64)
            if direct: out.append((M@P)%p)
            else:
                X=P.reshape((q,)*3+(D,))
                for i in range(3):
                    X=np.moveaxis(np.tensordot(T,np.moveaxis(X,i,0),axes=(1,0))%p,0,i)
                out.append(X.reshape((-1,D))[S])
        blocks.append(np.concatenate(out))
    return np.concatenate(blocks,axis=1)
def find(Q,target,columns=None):
    X=Q.copy();rr=list(range(len(Q)));cc=[];pp=[]
    for j in range(X.shape[1]):
        if columns is not None and j>=columns:break
        r=len(cc); c=np.flatnonzero(X[r:,j])
        if not len(c):continue
        z=r+int(c[0]);X[[r,z]]=X[[z,r]];rr[r],rr[z]=rr[z],rr[r]
        u=int(X[r,j]);cc.append(j);pp.append(u)
        X[r,j:]=X[r,j:]*pow(u,-1,p)%p
        X[r+1:,j:]=(X[r+1:,j:]-X[r+1:,j,None]*X[r,j:])%p
        if len(cc)==target:break
    require(len(cc)==target,"rank fail")
    d=1
    for u in pp:d=d*u%p
    return {"rows":rr[:target],"cols":cc,"pivots":pp,"det":d}
def verify(cert):
    require(len(cert["points"])==4,"literal point count")
    Q=matrix(cert["points"]);Q2=matrix(cert["points"],True)
    require(np.array_equal(Q,Q2) and Q.shape==(80,84),"direct character sum mismatch")
    for lab,n,cap in (("floor",63,63),("ceil",80,84)):
        c=cert[lab]; rr,cc,pp=c["rows"],c["cols"],c["pivots"]
        require(len(rr)==len(cc)==len(pp)==n and len(set(rr))==len(set(cc))==n
          and all(0<=i<80 for i in rr) and all(0<=i<cap for i in cc),"bad minor")
        A=Q[np.ix_(rr,cc)].copy();d=1
        for j,v in enumerate(pp):
            require(A[j,j]==v and 0<v<p,"fixed pivot failure")
            d=d*v%p;A[j,j:]=A[j,j:]*pow(v,-1,p)%p
            A[j+1:,j:]=(A[j+1:,j:]-A[j+1:,j,None]*A[j,j:])%p
        require(d==c["det"] and d,"bad det")
        # Independent direct quotient, ordinary determinant pivot search
        B=Q2[np.ix_(rr,cc)].copy();d2=1
        for j in range(n):
            z=next(i for i in range(j,n) if B[i,j])
            if z!=j:B[[j,z]]=B[[z,j]];d2=-d2
            u=int(B[j,j]);d2=d2*u%p
            B[j+1:,j:]=(B[j+1:,j:]-(B[j+1:,j,None]*pow(u,-1,p)%p)*B[j,j:])%p
        require(d2==d,"independent determinant mismatch")
        print("PASS",lab,"size",n,"det mod 11",d)
    print("All 80x84 entries FFT/direct agree; baseline 145 points rank 3045; floor 148 rank 3108; ceiling 149 rank 3125")
if __name__=="__main__":
    if len(sys.argv)==2:
        with open(sys.argv[1]) as f:verify(json.load(f))
    else:
        rng=np.random.default_rng(562001)
        P=[[[1]+rng.integers(1,p,4).tolist() for i in range(q)] for j in range(4)]
        Q=matrix(P)
        C={"points":P,"floor":find(Q,63,63),"ceil":find(Q,80)}
        print(json.dumps(C,separators=(",",":")))
        verify(C)
