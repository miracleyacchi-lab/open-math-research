#!/usr/bin/env python3
"""Exact conormal packet minors for a width-three interpolation theorem."""
P=1009

def check(a,k,b,m,v,seed):
    def draw(n):
        nonlocal seed
        out=[]
        for _ in range(n):
            seed=(1664525*seed+1013904223)%(1<<32)
            out.append(seed%P)
        return out
    def unit(n,i):return [int(j==i) for j in range(n)]
    X=[draw(a) for _ in range(k)]
    Z=[draw(3) for _ in range(k+b-m)]
    width=b+v
    n=3*a*width
    residue=n-k*width-a*b-m
    basis={}
    def add(x,y,z):
        row=[u*w*t%P for u in x for w in y for t in z]
        for i in range(n):
            if not row[i]:continue
            if i not in basis:
                inverse=pow(row[i],-1,P)
                basis[i]=[t*inverse%P for t in row]
                return
            row=[(u-row[i]*w)%P for u,w in zip(row,basis[i])]
    for j in range(width):
        for i in range(k): add(X[i],unit(width,j),Z[i])
    for j in range(b):
        for i in range(a): add(unit(a,i),unit(width,j),Z[j if j<m else k+j-m])
    for j in range(m):
        for h in range(3):add(X[j],unit(width,j),unit(3,h))
    if n-len(basis)!=residue:return False
    for l in range((residue+2)//3):
        x,y=draw(a),draw(width)
        for h in range(3):add(x,y,unit(3,h))
        if n-len(basis)!=max(0,residue-3*(l+1)):return False
    return True

def packets():
    for b in (0,3,4,5):
        for a in (4,5,6,7):
            for k in range(max(a,b),2*a):
                if a>=7 and ((k-a>=3 and k>=b+6) or (2*a-k>=4 and k>=b+3)):continue
                for v in ([3] if b==0 else [0,1,2]):
                    yield a,k,b,b,v
    for b in [3,4,5]:yield 3,3,b,0,0
    for k in [3,6]:yield 3,k,0,0,1

if __name__=='__main__':
    cnt=0;fail=[]
    for inp in packets():
        for i in range(2):
            if check(*inp,20261215+i):
                if i:print('seed offset',inp,i)
                cnt+=1;break
        else:fail.append(inp)
    print('success',cnt,'failed',fail)
    assert not fail and cnt==155
