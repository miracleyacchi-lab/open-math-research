"""Exact regression for even-four: integer routing, actual derivative rows and bin rank.
Python 3 only. Finite tests are not used as a substitute for the proof.
"""
from math import gcd
from collections import Counter

def ceil(a,b):return (a+b-1)//b
def data(b,c):
    r=ceil(4*b*c,b+c+2)
    if r%2 or r==2*b:return
    m=r//2;D=m-b;d=D+2;k=b-D;L=c-m
    assert D>=1 and k>=d and L>=1 and m*d>=k*L
    z=ceil(k*L,d)
    q,v=divmod(z,L)
    if q*d>=k:
        bins=[list(range(k*i//d,k*(i+1)//d)) for i in range(d)]
    else:
        assert v>0
        bins=[]
        for start in range(0,k*L,z):
            stop=min(start+z,k*L)
            cols=list(range(start//L,ceil(stop,L)))
            s=(-start)%L
            left=(-stop)%L
            if stop==start+z:
                assert (len(cols),left)==((q+1,L-v) if s==0 else
                                           (q+1,s-v) if s>=v else
                                           (q+2,L-v+s))
            else:
                assert left==0 and (len(cols)<=q or len(cols)==q+1 and 0<s<=v)
            bins.append(cols)
        assert 3<=len(bins)<=d
        bins+=[[] for i in range(d-len(bins))]
    assert sum(map(len,bins))<=k+d-1
    reg=[bins[1],bins[2]]
    der=sorted([bins[0],*bins[3:]],key=len,reverse=True)
    e=b-sum(map(len,der))
    assert e>=max(map(len,reg)) and len(der)==D and der[0]
    return m,k,L,z,q,v,reg,der,e

def prime(a):return all(a%j for j in range(2,int(a**.5)+1))
def field(z):
    p=ceil(10000,z)*z+1
    while not prime(p):p+=z
    for a in range(2,p):
        w=pow(a,(p-1)//z,p)
        if len({pow(w,i,p) for i in range(z)})==z:return p,w
    assert False

def rank(A,p):
    A=[v[:] for v in A]
    h=0
    for l in range(len(A[0])):
        i=next((i for i in range(h,len(A)) if A[i][l]),None)
        if i is None:continue
        A[i],A[h]=A[h],A[i]
        inv=pow(A[h][l],-1,p)
        R=[a*inv%p for a in A[h]]
        for i in range(h+1,len(A)):
            v=A[i][l]
            if v:A[i]=[(x-v*y)%p for x,y in zip(A[i],R)]
        h+=1
    return h

def test(b,c):
    m,k,L,z,q,v,reg,der,e=data(b,c)
    p,w=field(z)
    ts=[pow(w,i,p) for i in range(z)]
    fresh=[a for a in range(1,p) if a not in ts]
    ts+=fresh[:m-z]
    # M=I-S diag(alpha_j T^degree_j), with one tuned coefficient per cycle.
    g=gcd(v,L)
    N=z//g
    alpha=[pow(w,-j*N,p) if j<g else 1 for j in range(L)]
    Z=[]
    for i,t in enumerate(ts[:z]):
        j=i%g
        a=[0]*L;a[j]=1
        for _ in range(L//g):
            h=(j+v)%L
            x=a[j]*pow(alpha[j]*pow(t,q+int(j>=L-v),p),-1,p)%p
            assert a[h] in (0,x)
            a[h]=x;j=h
        assert j==i%g and a[j]==1
        Z.append(a)
    # Compute the monic basis, all moments, and full derivative rows exactly.
    H=[1]
    for t in ts:H=[(x-t*y)%p for x,y in zip(H+[0],[0]+H)]
    P=[[1] for _ in ts]
    for i,t in enumerate(ts):
        for h in range(1,m):P[i].append((P[i][-1]*t+H[h])%p)
    weights=[pow(prod([(t-u)%p for u in ts if u!=t],p),-1,p) for t in ts]
    A=[];R=[]
    pos=e
    markers=[]
    for block in der:
        pos+=len(block);markers.append(pos);pos+=1
    assert pos==m
    ids=[s for s in range(m) if s not in markers]
    assert len(ids)==b
    u=len(der[0])+1
    for a,block in zip(markers,der):
        if not block:continue
        ww=[weights[i]*pow(t,m-1-a,p)%p for i,t in enumerate(ts)]
        assert all(sum(ww[i]*P[i][s] for i in range(m))%p==0 for s in ids)
        for i,t in enumerate(ts[:z]):
            coeff=[ww[j]*((pow(x,u,p)-pow(t,u,p))*pow(x-t,-1,p) if j!=i
                           else u*pow(t,u-1,p))%p for j,x in enumerate(ts)]
            V=[0]*k
            for s in ids:
                val=sum(coeff[j]*P[j][s] for j in range(m))%p
                expected=pow(t,u-1-a+s,p) if 0<a-s<u else 0
                assert val==expected
                if s<e or s>a:assert val==0
                if a-len(block)<=s<a:
                    V[block[s-a+len(block)]]=val*pow(t,len(block)+1-u,p)%p
            assert V==poly(block,t,k,p)
            A.append([x*y%p for x in V for y in Z[i]])
    for block in reg:
        for i,t in enumerate(ts[:z]):
            A.append([x*y%p for x in poly(block,t,k,p) for y in Z[i]])
    assert rank(A,p)==k*L
    return k*L
def prod(A,p):
    u=1
    for a in A:u=u*a%p
    return u
def poly(block,t,k,p):return [pow(t,block.index(j),p) if j in block else 0 for j in range(k)]

if __name__=="__main__":
    counts=Counter(); ranks=[]
    for b in range(4,301):
        for c in range(b+1,3*(b-1)):
            case=data(b,c)
            if case is None: continue
            m,k,L,z,q,v,reg,der,e=case
            counts["route"]+=1
            counts["nontrivial_shift"]+=int(q*(m-b+2)<k)
            counts["exact_budget"]+=int(m*(m-b+2)==k*L)
            if b<=25 or (b,c) in [(30,52),(30,70),(38,49),(35,69),(40,55)]:
                ranks.append(test(b,c))
                counts["rank"]+=1
                counts["rank_shift"]+=int(q*(m-b+2)<k)
    print("strict matched checks",dict(counts),"max rank",max(ranks))
