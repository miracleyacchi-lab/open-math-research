#!/usr/bin/env python3
"""Exact one-fiber representative verification for the ternary orbit lifting lemma."""

import itertools, numpy as np,sys, time
p=7
def req(x,msg):
    if not x:raise ValueError(msg)
def rank3(A):
    A=np.asarray(A,dtype=np.int64).copy()%3; r=0;piv=[]
    for j in range(A.shape[1]):
        i=next((i for i in range(r,len(A)) if A[i,j]),None)
        if i is None:continue
        A[[i,r]]=A[[r,i]]
        A[r]=A[r]*int(A[r,j])%3
        for i in range(r+1,len(A)):
            A[i]=(A[i]-A[i,j]*A[r])%3
        piv.append(j);r+=1
        if r==len(A):break
    return r,piv
def build(m,J_in=None):
    h=np.eye(m,dtype=np.int64)[-1]
    H=np.array([v for v in itertools.product(range(3),repeat=m)
                if any(v) and next(t for t in v if t)==1 and tuple(v)!=tuple(h)],dtype=np.int64).T
    k=H.shape[1];L=H.copy()
    for u in np.eye(m,dtype=np.int64)[:2]:
        i=next(i for i in range(k) if np.array_equal(H[:,i],u))
        j=next(i for i in range(k) if np.array_equal(H[:,i],(u+h)%3))
        L[:,[i,j]]=L[:,[j,i]]
    req(np.all((L@H.T)%3==0),"orthogonality")
    n,P=rank3(H)
    req(n==m,"rank deficient H")
    free=[i for i in range(k) if i not in P]
    pool=L[:,free]
    J=np.asarray(J_in,dtype=np.int64)
    req(J.shape==(2*m,len(free)) and np.all((0<=J)&(J<3)) and np.array_equal(J[:m],pool)
        and rank3(J)[0]==2*m,"bad J")
    ts=(np.arange(3**(2*m),dtype=np.int64)[:,None]//3**np.arange(2*m-1,-1,-1))%3
    y=(ts@J)%3
    storage={tuple((H[:,P]@v)%3):v for v in itertools.product(range(3),repeat=m)}
    inv=np.array([storage[tuple(v)] for v in np.eye(m,dtype=np.int64)],dtype=np.int64).T
    req(np.array_equal(H[:,P]@inv%3,np.eye(m,dtype=np.int64)),"bad pivot solve")
    A=[]
    for h2 in (h,2*h):
        x=np.zeros((len(ts),k),dtype=np.int8)
        x[:,free]=y
        x[:,P]=((h2-y@H[:,free].T)@inv.T)%3
        req(np.all(x@H.T%3==h2),"bad fiber")
        A.append(x)
    S=np.where((ts[:,:m-1]==0).all(axis=1)&(ts[:,m-1]!=0))[0]
    req(len(S)==2*3**m,"bad E/B")
    return k,A,S,J
def dft(a,m,D):
    Y=a.reshape((3,)*(2*m)+(D,))
    for j in range(2*m):
        a,b,c=np.moveaxis(Y,j,0)
        Y=np.moveaxis(np.stack(((a+b+c)%7,(a+2*b+4*c)%7,(a+4*b+2*c)%7)),0,j)
    return Y.reshape((-1,D))
def dense(point,A,S,k,m):
    point=np.asarray(point,dtype=np.int64);D=2*k+1
    inv=np.array([[0]+[pow(int(x),-1,p) for x in t[1:]] for t in point],dtype=np.int64)
    blocks=[]
    for x in A:
        e=point[np.arange(k),x]
        # Per-factor reduction avoids 64-bit overflow at k=39.
        w=np.ones(len(x),dtype=np.int64)
        for i in range(k):w=w*e[:,i]%7
        dx=(w[:,None,None]*inv[np.arange(k),x][:,:,None]*(x[:,:,None]==np.array([1,2])))%7
        Y=dft(np.concatenate((w[:,None],dx.reshape((len(x),2*k))),axis=1).astype(np.int16),m,D)
        blocks.append(Y[S])
    return np.concatenate(blocks,axis=0)

def stable_det(A):
    B=A.copy()
    det=1
    for j in range(len(B)):
        pivot=int(B[j,j])
        req(bool(pivot),"bad fixed pivot order")
        det=det*pivot%7
        B[j,j:]=B[j,j:]*pow(pivot,-1,7)%7
        C=B[j+1:,j:]
        C[:]=(C-C[:,0,None].copy()*B[j,j:])%7
    return det

def validate(cert):
    m=4
    k,A,S,J=build(m,cert["J"])
    D=1+2*k
    P=cert["points"]
    req(k==39 and D==79 and [len(v) for v in A]==[6561,6561],"wrong target/fiber")
    req(len(P)==5 and all(len(y)==k and all(len(v)==3 and v[0]==1 and all(type(x) is int and 0<x<7 for x in v)
              for v in y) for y in P),"invalid fixed physical points")
    Q=np.concatenate([dense(y,A,S,k,m) for y in P],axis=1)
    for label,rank,cols_cap in (("lower",316,316),("upper",324,395)):
        me=cert[label]
        r,c=me["rows"],me["columns"]
        req(len(r)==len(c)==rank and len(set(r))==len(set(c))==rank
            and all(type(x) is int and 0<=x<324 for x in r)
            and all(type(x) is int and 0<=x<cols_cap for x in c),"invalid minor")
        d=stable_det(Q[np.ix_(r,c)])
        req(d!=0 and d==me["det"],"zero or mismatched determinant")
        print(f"39 ternary factors, trivial B-character fiber: {label} minor {rank}x{rank}; det mod 7 = {d}")
    print(f"PASS fixed physical points, fixed B, one 324-row quotient fiber")


def parent_setup(cert, Jextra=None):
    m=4; k=39; D=79
    h=np.eye(m,dtype=np.int64)[-1]
    H=np.array([v for v in itertools.product(range(3),repeat=m)
                if any(v) and next(t for t in v if t)==1 and tuple(v)!=tuple(h)],dtype=np.int64).T
    _,P=rank3(H); free=[i for i in range(k) if i not in P]
    J=np.asarray(cert["J"]); E=np.asarray(Jextra)
    req(E.shape==(3,35) and rank3(np.concatenate((J,E),axis=0))[0]==11,"bad nested group")
    ts=(np.arange(3**8,dtype=np.int64)[:,None]//3**np.arange(7,-1,-1))%3
    y0=(ts@J)%3
    storage={tuple((H[:,P]@v)%3):v for v in itertools.product(range(3),repeat=m)}
    inv=np.array([storage[tuple(v)] for v in np.eye(m,dtype=np.int64)],dtype=np.int64).T
    S=np.where((ts[:,:m-1]==0).all(axis=1)&(ts[:,m-1]!=0))[0]
    return H,P,free,E,y0,inv,S,h
def get_block(t,setup):
    H,P,free,E,y0,inv,S,h=setup
    y=(y0+np.asarray(t)@E)%3
    A=[]
    for h2 in (h,2*h):
        x=np.zeros((len(y),39),dtype=np.int8)
        x[:,free]=y
        x[:,P]=((h2-y@H[:,free].T)@inv.T)%3
        req(np.all(x@H.T%3==h2),"bad physical block")
        A.append(x)
    return A,S
def reduce_old(Q,nold=316, info=None):
    X=Q.astype(np.int16).copy()
    rr=list(range(len(X))); piv=[]
    for j in range(nold):
        if info is None:
            cand=np.flatnonzero(X[j:,j])
            req(len(cand)>0,"old rank deficient in this block")
            z=j+int(cand[0])
        else:
            z=rr.index(info["rows"][j]);req(z>=j,"bad previous row")
        X[[j,z]]=X[[z,j]];rr[j],rr[z]=rr[z],rr[j]
        u=int(X[j,j]);req(u>0,"old pivot zero");piv.append(u)
        X[j,j:]=X[j,j:]*pow(u,-1,p)%p
        X[j+1:,j:]=(X[j+1:,j:]-X[j+1:,j,None]*X[j,j:])%p
    info2={"rows":rr,"pivots":piv}
    if info is not None: req(info==info2,"old fixed elimination mismatch")
    return X[nold:,nold:],info2
def redminor(Q, cap, target, info=None):
    X=Q[:,:cap].copy();rr=list(range(len(X)));cc=[];pp=[];r=0
    for j in range(cap):
        if info is None:
            cand=np.flatnonzero(X[r:,j])
            if not len(cand):continue
            z=r+int(cand[0])
        else:
            if j not in info["columns"]: continue
            z=rr.index(info["rows"][r]);req(z>=r,"bad fixed pivot row")
        X[[r,z]]=X[[z,r]];rr[r],rr[z]=rr[z],rr[r]
        u=int(X[r,j]);req(u>0,"zero pivot");pp.append(u); cc.append(j)
        X[r,j:]=X[r,j:]*pow(u,-1,7)%7
        X[r+1:,j:]=(X[r+1:,j:]-X[r+1:,j,None]*X[r,j:])%7
        r+=1
        if r==target:break
    req(r==target,"new rank deficient")
    d=1
    for u in pp:d=d*u%7
    iv={"rows":rr[:r],"columns":cc,"pivots":pp,"det":d}
    if info is not None: req(info==iv,"fixed new minor mismatch")
    return iv
def execute(cert1, cert2, check=False):
    setup=parent_setup(cert1,cert2["extra"])
    old=cert1["points"][:4]; new=cert2["new"]
    req(len(new)==3 and all(len(Y)==39 and all(len(x)==3 and x[0]==1 and all(type(v)==int and 0<v<7 for v in x) for x in Y) for Y in new),"bad fixed new points")
    compact=[]; infos=[]
    for i,t in enumerate(itertools.product(range(3),repeat=3)):
        A,S=get_block(t,setup)
        Q=np.concatenate([dense(Y,A,S,39,4) for Y in old+new],axis=1)
        R,ii=reduce_old(Q,316,cert2["blocks"][i] if check else None)
        req(R.shape==(8,237),"bad quotient shape")
        infos.append(ii);compact.append(R)
        if i%9==8:print("fixed merged fibers",i+1,"/27",file=sys.stderr)
    R=np.concatenate(compact,axis=0)
    lo=redminor(R,158,158,cert2["lower"] if check else None)
    up=redminor(R,237,216,cert2["upper"] if check else None)
    if check:
        print("PASS 27 exact prior316-rank fibers; merged residual 216")
        print("two new B' orbits: rank increment per merged fiber=158, det mod7",lo["det"])
        print("three new B' orbits: rank increment per merged fiber=216, det mod7",up["det"])
    else:
        cert2["blocks"]=infos;cert2["lower"]=lo;cert2["upper"]=up
    return cert2

if __name__=="__main__":
    import json
    with open(sys.argv[1],encoding="utf-8") as f: old=json.load(f)
    rng=np.random.default_rng(243877)
    E=rng.integers(0,3,size=(3,35)).tolist()
    new=[[[1]+rng.integers(1,7,size=2).tolist() for i in range(39)] for j in range(3)]
    data={"extra":E,"new":new}
    data=execute(old,data)
    print(json.dumps(data,separators=(",",":")))
