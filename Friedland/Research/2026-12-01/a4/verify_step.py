#!/usr/bin/env python3
"""Standard-library independent audit of the width growth and Q_m examples.
No result from the finite tests is used as a substitute for the all-width proof.
"""
import json
from verify_a4_base import X as BASE_X,Y as BASE_Y,Z as BASE_Z
P=101

def rref(rows):
    A=[list(map(lambda z:z%P,row)) for row in rows]
    if not A:raise ValueError('no rows')
    n,m=len(A),len(A[0]);rank=0;piv=[];sgn=1;det=1
    for col in range(m):
        if rank>=n:break
        pivot=next((i for i in range(rank,n) if A[i][col]),None)
        if pivot is None:continue
        if pivot!=rank:A[pivot],A[rank]=A[rank],A[pivot];sgn=-sgn
        q=A[rank][col];det=(det*q)%P
        inv=pow(q,-1,P)
        for jj in range(col,m):A[rank][jj]=A[rank][jj]*inv%P
        for ii in range(n):
            if ii==rank:continue
            fac=A[ii][col]
            if fac:
                for jj in range(col,m):A[ii][jj]=(A[ii][jj]-fac*A[rank][jj])%P
        piv.append(col);rank+=1
    return A,piv,rank,(sgn*det)%P

def kernel_1(rows):
    A,piv,rank,_=rref(rows);nc=len(rows[0]);free=[j for j in range(nc) if j not in piv]
    if len(free)!=1:raise ValueError(f'not a hyperplane: rank {rank}/{nc}')
    n=[0]*nc;n[free[0]]=1
    for t,c in enumerate(piv):n[c]=-A[t][free[0]]%P
    return n

def normal_projected(X,V):
    m=len(V[0]);r=len(X)
    columns=[[X[t][2+i]*V[t][j]%P for i in range(2) for j in range(m)] for t in range(r)]
    normal=kernel_1(columns)
    if rref([normal[:m],normal[m:]])[2]!=2:raise ValueError('not rank two')
    assert all(sum(c*w for c,w in zip(col,normal))%P==0 for col in columns)
    return [normal[:m],normal[m:]]

def tangent(X,Y,Z):
    m=len(Y[0]);a=4;r=len(X);A=[]
    for i in range(a):
        for j in range(m):
            for k in range(m):
                row=[]
                for t in range(r):
                    for h in range(a):row.append((1 if h==i else 0)*Y[t][j]*Z[t][k]%P)
                    for h in range(m):row.append(X[t][i]*(1 if h==j else 0)*Z[t][k]%P)
                    for h in range(m):row.append(X[t][i]*Y[t][j]*(1 if h==k else 0)%P)
                A.append(row)
    return A

def q_example(m):
    X=[];V=[]
    for j in range(1,m):
        X.append([0,0,1,0]);V.append([int(k==j) for k in range(m)])
    for j in [0]+list(range(2,m)):
        X.append([0,0,0,1]);V.append([int(k==j) for k in range(m)])
    X.append([0,0,1,1]);V.append([1,-1]+[0]*(m-2))
    NZ=normal_projected(X,V)
    assert len(X)==2*m-1
    return {'m':m,'projected_rank':2*m-1,'annihilator_rank':2,'normal':NZ}

def verify():
    X=[row[:] for row in BASE_X];Y=[row[:] for row in BASE_Y];Z=[row[:] for row in BASE_Z]
    m=3;r=len(X)
    oldrank=rref(tangent(X,Y,Z))[2];assert oldrank==36
    NZ=normal_projected(X,Z);NY=normal_projected(X,Y)
    jk=next(((j,k) for j in range(m) for k in range(m) if (NZ[0][j]*NY[1][k]-NZ[1][j]*NY[0][k])%P),None)
    assert jk is not None
    j,k=jk
    newX=X+[[1,0,0,0],[0,1,0,0]]
    newY=[row+[0] for row in Y]+[[0]*m+[1],[int(t==k) for t in range(m)]+[1]]
    newZ=[row+[0] for row in Z]+[[0]*m+[1],[int(t==j) for t in range(m)]+[1]]
    lifted=rref(tangent(newX,newY,newZ))[2]
    assert lifted==64
    demos=[q_example(q) for q in range(2,11)]
    print(json.dumps({'status':'A4_WIDTH_STEP_AUDIT_ACCEPTED','prime':101,'base_rank':oldrank,'base_normal_Z':NZ,'base_normal_Y':NY,'choose_z0_coordinate':j,'choose_y0_coordinate':k,'coupling_determinant_mod101':(NZ[0][j]*NY[1][k]-NZ[1][j]*NY[0][k])%P,'lifted_width':4,'lifted_rank':lifted,'lifted_target':64,'all_m_hyperplane_examples':len(demos),'m_range':[2,10]},sort_keys=True))

if __name__=='__main__':verify()
