#!/usr/bin/env python3
"""Exact witnesses for bounded small individual-rank residual formats."""
import numpy as np

def residual_2():
    out=[]
    for a in range(5,10):
        for b in range(a,10):
            for c in range(b+1,(a-1)*(b-1)):
                L=a+b-2;r=(a*b*c+L+c-1)//(L+c)
                if r<=2*(L-2) and all(r%x for x in (a,b,c)) and not(c%3==0 and (3*r)%c==0):
                    out.append((a,b,c,r))
    return out

def residual_3():
    out=[]
    for a in range(4,10):
        for b in range(a,10):
            for c in range(b+1,(a-1)*(b-1)):
                S=a+b;L=S-2;r=(a*b*c+L+c-1)//(L+c)
                if S+3*c<=44 and r<=3*(L-3) and 3*(r-16+5)<=4*(S-8) and all(r%x for x in (a,b,c)) and not(c%3==0 and (3*r)%c==0):
                    out.append((a,b,c,r))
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
    u=residual_2(); v=residual_3()
    print("individual rank 2 residuals:",u)
    print("individual rank 3, zero complementary restriction residuals:",v)
    assert len(u)==4 and len(v)==8 and len(set(u+v))==9
    for a,b,c,r in sorted(set(u+v)):
        ranks=[literal_tangent_rank(a,b,c,r,q,20261215) for q in (1009,1013)]
        print((a,b,c,r),ranks,"of",a*b*c,flush=True)
        assert ranks==[a*b*c,a*b*c]
