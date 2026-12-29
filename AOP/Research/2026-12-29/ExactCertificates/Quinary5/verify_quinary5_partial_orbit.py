#!/usr/bin/env python3
import json,sys,numpy as np
from verify_quinary5 import q,p,D,require,setup,matrix,verify

def translate(P,a):
    T=[]
    for i,row in enumerate(P):
        z=[row[(x+a*i)%q] for x in range(q)]
        T.append([v*pow(z[0],-1,p)%p for v in z])
    return T
def groups(P):
    A,S,Y=setup();taus=(Y[S]@np.array([2,3,4]))%q
    Q=matrix([P]);require(np.array_equal(Q,matrix([P],True)),"base direct comparison")
    return [Q[np.concatenate([20*j+np.where(taus==a)[0] for j in range(4)])] for a in range(1,q)]
def fixedminor(Q,cert,k):
    rr,cc,pp=cert["rows"],cert["cols"],cert["pivots"]
    require(len(rr)==len(cc)==len(pp)==k and len(set(rr))==len(set(cc))==k
      and all(0<=x<Q.shape[0] for x in rr) and all(0<=x<Q.shape[1] for x in cc),"invalid fixed minor")
    X=Q[np.ix_(rr,cc)].copy();d=1
    for j,u in enumerate(pp):
        require(0<u<p and X[j,j]==u,"minor pivot")
        d=d*u%p;X[j,j:]=X[j,j:]*pow(u,-1,p)%p
        X[j+1:,j:]=(X[j+1:,j:]-X[j+1:,j,None]*X[j,j:])%p
    require(d==cert["det"] and d,"minor determinant")
    return d
def verify_partial(C):
    P=C["point"];Q=groups(P)
    K=np.array(C["kernel"],dtype=np.int64)
    require(K.shape==(4,21),"kernel shape")
    for i,U in enumerate(Q):
        require(U.shape==(20,21) and np.any(K[i]) and np.all(U@K[i]%p==0),"bad kernel")
        print("tau",i+1,"rank20 det",fixedminor(U,C["tauMinors"][i],20))
    print("four kernel vectors det",fixedminor(K.T,C["minor"],4))
    O=[translate(P,a) for a in range(4)]
    require(O==C["translated"]["points"],"physical translation not identical")
    verify(C["translated"])

if __name__=="__main__":
    with open(sys.argv[1],encoding="utf-8") as f: verify_partial(json.load(f))
