#!/usr/bin/env python3
import itertools,sys,json,numpy as np
p=101
def require(b,msg):
    if not b:raise ValueError(msg)
def jac(dims,points):
    X=np.array(list(itertools.product(*(range(d) for d in dims))),dtype=np.int64)
    out=[]
    for point in points:
        require([len(y) for y in point]==dims and all(y[0]==1 for y in point),"invalid normalized point")
        f=np.stack([np.array(y)[X[:,i]] for i,y in enumerate(point)],axis=1)
        cols=[np.prod(f,axis=1)%p]
        for i,d in enumerate(dims):
            u=np.prod(np.delete(f,i,axis=1),axis=1)%p
            cols.extend(u*(X[:,i]==j) for j in range(1,d))
        out.append(np.stack(cols,axis=1))
    return np.concatenate(out,axis=1).astype(np.int64)
def rref(Q):
    A=Q.copy()%p;r=0;rr=list(range(len(A)));cc=[];vv=[]
    for j in range(A.shape[1]):
        c=np.flatnonzero(A[r:,j])
        if not len(c):continue
        z=r+int(c[0]);A[[r,z]]=A[[z,r]];rr[r],rr[z]=rr[z],rr[r]
        u=int(A[r,j]);vv.append(u);cc.append(j)
        A[r]=A[r]*pow(u,-1,p)%p
        for i in range(len(A)):
            if i!=r:A[i]=(A[i]-A[i,j]*A[r])%p
        r+=1
        if r==len(A): break
    return A,rr[:r],cc,vv
def null(Q):
    A,rr,cc,vv=rref(Q)
    rem=[i for i in range(Q.shape[1]) if i not in cc]
    basis=[]
    for j in rem:
        v=np.zeros(Q.shape[1],dtype=np.int64);v[j]=1
        for i,k in enumerate(cc):v[k]=-A[i,j]%p
        basis.append(v)
    return np.array(basis)
def dminor(Q,rr,cc):
    A=Q[np.ix_(rr,cc)].copy();n=len(A);pp=[];d=1
    for j in range(n):
        z=int(A[j,j]);require(z!=0,"fixed pivot zero")
        pp.append(z);d=d*z%p
        A[j,j:]=A[j,j:]*pow(z,-1,p)%p
        A[j+1:,j:]=(A[j+1:,j:]-A[j+1:,j,None]*A[j,j:])%p
    return {"rows":rr,"cols":cc,"pivots":pp,"det":d}
def getminor(Q,target):
    _,rr,cc,_=rref(Q);require(len(rr)>=target,"rank too small")
    return dminor(Q,rr[:target],cc[:target])
def expectminor(Q,c,t):
    require(len(c["rows"])==len(c["cols"])==len(c["pivots"])==t
     and len(set(c["rows"]))==len(set(c["cols"]))==t,"invalid fixed minor")
    require(dminor(Q,c["rows"],c["cols"])==c,"fixed minor mismatch")
def check_corner(P,info=None):
    J=jac([2,2,2],P);U=J[:,::4]
    # Q is an explicit basis of U-annihilator, for quotient W/U coordinates.
    Q=null(U.T);require(Q.shape==(4,8) and np.all(Q@U%p==0),"bad quotient")
    us=getminor(U,4);js=getminor(J,8)
    normals=[];ms=[]
    for i in range(4):
        T=Q@J[:,4*i:4*(i+1)]%p
        require(np.all(T[:,0]==0),"line not killed")
        norm=null(T.T);require(norm.shape==(1,4),"wrong hyperplane")
        normals.append(norm[0].tolist());ms.append(getminor(T,3))
    ns=getminor(np.array(normals),4)
    c={"quotient":Q.tolist(),"normals":normals,"Uminor":us,"WspanMinor":js,"ViMinors":ms,"normalMinor":ns}
    if info is not None:require(c==info,"fixed corner chart mismatch")
    return c
def make_base(P,info=None):
    J=jac([2,2,2,3,3],P)
    require(J.shape==(72,72),"bad base")
    c=getminor(J,72) if info is None else info
    expectminor(J,c,72)
    return c
def verify(C):
    require(len(C["cornerPoints"])==4 and len(C["basePoints"])==9,"wrong fixed point counts")
    w=check_corner(C["cornerPoints"],C["corner"])
    b=make_base(C["basePoints"],C["base"])
    print("PASS W0 independence det",w["Uminor"]["det"],"W tangent full det",w["WspanMinor"]["det"])
    print("PASS four quotient hyperplanes det",[m["det"] for m in w["ViMinors"]],"four normals independent det",w["normalMinor"]["det"])
    # independent Bareiss for base square determinant of modular entries
    Q=jac([2,2,2,3,3],C["basePoints"])[np.ix_(b["rows"],b["cols"])].astype(object).tolist()
    previous=1
    for j in range(71):
        d=Q[j][j];require(d!=0,"Bareiss zero pivot")
        for i in range(j+1,72):
            for k in range(j+1,72):
                u=d*Q[i][k]-Q[i][j]*Q[j][k]
                require(u%previous==0,"Bareiss exact division")
                Q[i][k]=u//previous
            Q[i][j]=0
        previous=d
    require(Q[71][71]%p==b["det"],"base Bareiss mismatch")
    print("PASS base (2,2,2,3,3) nine-point 72x72 minor det",b["det"],"mod101, Bareiss agrees")
if __name__=="__main__":
    if len(sys.argv)==2:
        with open(sys.argv[1]) as f:verify(json.load(f))
    else:
        rg=np.random.default_rng(222333)
        def points(dims,s):return [[[1]+rg.integers(1,p,d-1).tolist() for d in dims] for i in range(s)]
        P=points([2,2,2],4);B=points([2,2,2,3,3],9)
        C={"cornerPoints":P,"corner":check_corner(P),"basePoints":B,"base":make_base(B)}
        print(json.dumps(C,separators=(",",":")))
        verify(C)
