"""Sufficient quotas for arbitrary core width and separate scalar schedules.

This evaluates the paper's criterion; it is not a decision test for generic rank.
"""
from dataclasses import dataclass

@dataclass(frozen=True)
class Parameters:
    s:int; m:int; r:int; h:int; k:int; W:int; e:int; Q:int; A:int; L:int

def parameters(s,m,h):
    d=s-1
    assert s>=3 and m>=2*s and 2<=h<=d
    r=(s*m*m+m+d-1)//(m+d)
    W=m-h;k=r-s*W;e=d-h;Q=h*h-k;A=Q-e*W
    assert 1<=k<=h*h and A>0
    L=min(h,k,(d-2*e)//2)
    assert L>=1
    return Parameters(s,m,r,h,k,W,e,Q,A,L)

def core_dimensions(h,U,z):
    assert h>=2 and U>=0 and z>=0
    if z==0:return 0,0
    M=min(U,2*h-2) if z==1 else min(2*U,2*z*(h-1))
    J=min(U,z*(2*h-z-1)) if z<=h else U
    assert M<=2*J
    return M,J

def quota_cap(P,q2,q3,Z,X,Y):
    F=P.W-4*q2-6*q3
    assert min(q2,q3)>=0 and (F==0 or F>=2)
    assert len(Z)==P.s and min(Z)>=0 and sum(Z)<=P.k
    for j in (0,1):
        assert len(X[j])==len(Y[j])==P.s
        assert all(0<=v<=q2*P.L for v in X[j]) and sum(X[j])<=q2*P.k
        assert all(0<=v<=q3*P.L for v in Y[j]) and sum(Y[j])<=q3*P.k
    U=max(0,P.Q-P.e*F);cap=0;residuals=[]
    for i,z in enumerate(Z):
        M,J=core_dimensions(P.h,U,z)
        R=[max(0,P.A-4*X[j][i]-6*Y[j][i]) for j in (0,1)]
        cap+=max(0,R[0]+R[1]-M,R[0]-J,R[1]-J)
        residuals.append(R)
    return cap,residuals

def pack(counts,q,k,L):
    """Cyclic token packing, one count per pair in each returned block."""
    if q==0:
        assert not any(counts)
        return []
    assert max(counts,default=0)<=q*L and sum(counts)<=q*k
    slots=[[0]*len(counts) for _ in range(q)];at=0
    for i,count in enumerate(counts):
        whole,rem=divmod(count,q)
        for row in slots:row[i]=whole
        for shift in range(rem):slots[(at+shift)%q][i]+=1
        at=(at+rem)%q
    assert all(max(row,default=0)<=L and sum(row)<=k for row in slots)
    assert [sum(row[i] for row in slots) for i in range(len(counts))]==list(counts)
    return slots

def plans(P,q2,q3,X,Y):
    result=[]
    for j in (0,1):
        for width,q,counts in ((2,q2,X[j]),(3,q3,Y[j])):
            result.extend((width,j,row,True) for row in pack(counts,q,P.k,P.L))
    F=P.W-4*q2-6*q3
    if F:result.append((F,0,[0]*P.s,False))
    assert sum(x[0] for x in result)==P.W
    return result
