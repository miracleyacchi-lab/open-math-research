#!/usr/bin/env python3
"""Exact finite checks of the two-block reduced scalar channel; not full H3 ranks."""
from math import isqrt
import json

def isprime(x):
    return x > 1 and all(x % j for j in range(2, isqrt(x)+1))

def rk(x, p):
    x = [list(row) for row in x]
    k = 0
    if not x: return 0
    for j in range(len(x[0])):
        z = next((i for i in range(k,len(x)) if x[i][j] % p),None)
        if z is None: continue
        x[k],x[z]=x[z],x[k]
        h=pow(x[k][j],-1,p)
        for i in range(k+1,len(x)):
            r=x[i][j]*h%p
            if r: x[i]=[(a-r*b)%p for a,b in zip(x[i],x[k])]
        k+=1
    return k

def nodes(n,p):
    for x in range(2,p):
        z=pow(x,(p-1)//n,p)
        ns=[pow(z,i,p) for i in range(n)]
        if len(set(ns))==n:return ns
    raise ValueError

def check(a,s,u):
    alpha=a-1
    chi=alpha-s
    assert u>=max(s+4,chi) and 0<s<alpha
    b=alpha*u+s-alpha+1
    r=(a-2)*b-a+3
    E=2*b+a-3
    L=alpha*u+s
    M=(2*u-1)*(2*u+1)
    p=(1+(3*b)//M)*M+1
    while not isprime(p): p+=M
    mark=nodes(2*u-1,p)
    rec=nodes(2*u+1,p)
    lam=next(l for l in range(1,p) if not set(mark)&{l*t%p for t in rec})
    w=[pow(t,u,p) for t in mark]+[lam*pow(t,u+1,p)%p for t in rec]
    w+= [j for j in range(1,2*b+1) if j not in set(w)][:b-len(w)]
    assert b>=4*u+1 and len(set(w))==b
    modes=[]
    for v,tt,mult,left,right in [(u,mark,1,0,2*u-1),(u+1,rec,lam,2*u-1,4*u)]:
        n=len(tt)
        B=b-n
        h=v-1
        N=n+(a-5)*h
        own=set(range(left,right))
        assert B+1-N==L-alpha*v
        cols=[[pow(t,j,p) for t in tt] for j in range(n)]
        assert rk(cols,p)==n
        for i in range(1,p):
            R1=[(pow(t,v-1,p)+t+i)%p for t in tt]
            R2=[(pow(t,v-1,p)+t*t+2*i+1)%p for t in tt]
            if 0 in R1 or 0 in R2:continue
            radial=[[y*pow(t,j,p)%p for j in range(v)]+[-x*pow(t,j,p)%p for j in range(v)] for x,y,t in zip(R1,R2,tt)]
            if rk(radial,p)==n:break
        else:raise AssertionError
        assert rk([R1,R2,cols[0],cols[v-1]],p)==4
        for j in range(b):
            vert=[[pow(t,k,p) for k in range(v)]+[(mult*pow(t,v,p)+w[j])*pow(t,k,p)%p for k in range(v)] for t in tt]
            assert rk(vert,p)==2*v-1
            if j in own:
                t=tt[j-left]
                assert rk(vert+[[0]*v+[pow(t,k,p) for k in range(v)]],p)==2*v
            else:
                Q2=[pow(mult,-1,p)*pow(t,v-1,p)%p for t in tt]
                Q1=[(-1-w[j]*x)%p for x in Q2]
                assert all((x+(mult*pow(t,v,p)+w[j])*y)%p==0 for x,y,t in zip(Q1,Q2,tt))
        tvec=R1+[0]*(N-n)
        basis=[[int(i==j) for i in range(N)] for j in range(N)]
        if v==u:
            A=[tvec]+[[0]*N for _ in range(s-1)]+basis[1:]
            assert len(A)==B and rk(A+[tvec],p)==N
            extract=[[pow(n,-1,p)*pow(t,-j-3,p)%p for t in tt] for j in range(s)]
            forced=[R1,R2,cols[0],cols[v-1]]
            lifted=cols[3:s+3]
            for i,op in enumerate(extract):
                dot=lambda row:sum(x*y for x,y in zip(op,row))%p
                assert [dot(row) for row in forced]==[0]*4
                assert [dot(row) for row in lifted]==[int(i==j) for j in range(s)]
        else:
            A=basis[1:n]+basis[n+chi:]
            assert len(A)==B and rk(A+[tvec],p)==N-chi
            dual=[[pow(n,-1,p)*pow(t,-v-q,p)%p for t in tt] for q in range(h)]
            C=[[sum(x*y for x,y in zip(f,row))%p for f in dual] for row in cols]
            assert C[:v]==[[0]*h for _ in range(v)]
            projected=[[0]*n+y+[0]*(N-n-h) for y in C[v:v+chi]]
            assert rk(A+[tvec]+projected,p)==N
            for i in range(chi):
                for j in range(s):
                    modes.append([projected[i][n+k]*sum(x*y for x,y in zip(extract[j],z))%p for k in range(chi) for z in lifted])
    assert rk(modes,p)==s*chi
    c=r*L//E
    assert b<c<(a-1)*(b-1) and (a*b*c+L+c-1)//(L+c)==r
    T=2*c-r
    J=c-u*T
    assert T>=0 and J>=0 and chi*J-s*(T-J)==r*L-c*E
    return [a,b,c,s,u,p,s*chi]

data=[check(a,s,max(s+4,a-1-s)) for a in range(6,12) for s in range(1,a-1)]
print(json.dumps(dict(status='PASS',pairs=len(data),sum_hom_rank=sum(r[-1] for r in data),columns=['a','b','c','s','u','prime','hom_rank'],data=data)))
