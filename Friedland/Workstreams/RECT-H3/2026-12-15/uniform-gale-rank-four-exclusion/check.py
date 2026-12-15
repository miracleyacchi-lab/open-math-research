#!/usr/bin/env python3
"""Exact finite residuals after the symbolic rank-four reductions."""
import numpy as np

def residual_formats():
    out = []
    for a in range(4, 10):
        for b in range(a, 22):
            for c in range(b+1, (a-1)*(b-1)):
                L = a+b-2
                r = (a*b*c+L+c-1)//(L+c)
                if any(r % x == 0 for x in (a,b,c)):
                    continue  # established three-axis divisibility theorem
                if c % 3 == 0 and (3*r) % c == 0:
                    continue  # established denominator-three theorem
                remains=[]
                for k in range(2,a):
                    if r > k*(L-k):
                        continue
                    if k == 2 and not (a >= 5 and b <= 9):
                        continue
                    if k >= 3 and a >= 6:
                        continue
                    if a == 4 and k == 3 and b >= 10:
                        continue
                    if a == 5 and k == 4 and b >= 9:
                        continue
                    v=4*(k*(a+b-k)+c-4)-2*r*k
                    delta=max(0,k*(a-k)-max(0,a+k-b)**2//4)
                    for ell in range(4):
                        if (k == 2 and ell == 0) or ell > (a-k)*(b-k):
                            continue
                        basis=(3-ell)*max(0,delta-ell)
                        if a == 4 and k == 3 and ell <= 1:
                            basis=max(basis,(6*(b-3),3*(b-4))[ell])
                        coeff=(r-4)*max(1,ell)
                        pairs=r*(ell if k == a-1 else 1) if ell else 0
                        if v > basis+coeff+pairs:
                            remains.append((k,ell,v-basis-coeff-pairs))
                if remains:
                    out.append((a,b,c,r,remains))
    return out

def literal_tangent_rank(a,b,c,r,prime,seed):
    def draw(n):
        nonlocal seed
        v=[]
        for _ in range(n):
            seed=(1664525*seed+1013904223) & 0xffffffff
            v.append(seed%prime)
        return np.asarray(v,dtype=np.int64)[:,None]
    A,B,C = (np.eye(n,dtype=np.int64) for n in (a,b,c))
    mats=[]
    for _ in range(r):
        x,y,z=draw(a),draw(b),draw(c)
        mats.extend((np.kron(np.kron(A,y),z),
                     np.kron(np.kron(x,B),z),
                     np.kron(np.kron(x,y),C)))
    mat=np.hstack(mats)%prime
    rows, cols=mat.shape
    p=0
    for col in range(cols):
        js=np.flatnonzero(mat[p:,col])
        if not len(js):
            continue
        j=p+js[0]
        mat[[p,j]]=mat[[j,p]]
        mat[p,col:]=mat[p,col:]*pow(int(mat[p,col]),-1,prime)%prime
        mat[p+1:,col:]=(mat[p+1:,col:]-mat[p+1:,col,None]*mat[p,col:])%prime
        p+=1
        if p==rows:
            break
    return p

if __name__ == "__main__":
    entries=residual_formats()
    assert [row[:3] for row in entries]==[(4,4,7),(4,5,8),(4,6,13),(5,5,6),(5,5,7),(5,5,8),(5,5,10)]
    for a,b,c,r,gates in entries:
        v=[literal_tangent_rank(a,b,c,r,p,20261215) for p in (1009,1013)]
        print((a,b,c,r),gates,v,"of",a*b*c,flush=True)
        assert v==[a*b*c,a*b*c]
