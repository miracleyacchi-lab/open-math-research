#!/usr/bin/env python3
import json,sys,numpy as np
from verify_five_factor_equal_axes_seed import p,require,jac,expectminor

def bareiss_residue(Q,c):
    A=Q[np.ix_(c["rows"],c["cols"])].astype(object).tolist()
    n=len(A);previous=1
    for j in range(n-1):
        u=A[j][j];require(u!=0,"Bareiss zero pivot")
        for i in range(j+1,n):
            for k in range(j+1,n):
                v=u*A[i][k]-A[i][j]*A[j][k];require(v%previous==0,"Bareiss division")
                A[i][k]=v//previous
            A[i][j]=0
        previous=u
    return A[n-1][n-1]%p
def verify_delta(C):
    P=C["delta1"]["points"];Q=jac([2,2,2,2,3],P)
    require(len(P)==7 and Q.shape==(48,49),"bad delta1 physical shape")
    for lab,n,cap in (("lower",42,42),("upper",48,49)):
        c=C["delta1"][lab];X=Q[:,:cap];expectminor(X,c,n)
        require(bareiss_residue(X,c)==c["det"],"delta1 Bareiss")
        print("PASS delta1 (2,2,2,2,3)",lab,n,"minor det mod101",c["det"])
    P=C["delta2"]["points"];Q=jac([2,2,2,2,4],P)
    require(len(P)==8 and Q.shape==(64,64),"bad delta2 physical shape")
    c=C["delta2"]["perfect"];expectminor(Q,c,64)
    require(bareiss_residue(Q,c)==c["det"],"delta2 Bareiss")
    print("PASS delta2 (2,2,2,2,4) perfect64 minor det mod101",c["det"])

if __name__=="__main__":
    with open(sys.argv[1],encoding="utf-8") as f: verify_delta(json.load(f))
