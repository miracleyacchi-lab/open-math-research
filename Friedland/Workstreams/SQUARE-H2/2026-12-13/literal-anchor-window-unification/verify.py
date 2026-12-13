#!/usr/bin/env python3
"""Exact reference replay for the 58 literal-anchor first-axis packet profiles.
Uses integer modular elimination, with NumPy for efficient row updates.
Does not generate any global tangent matrix.
"""
import json
from pathlib import Path
import numpy as np

P = 1009

class LCG:
    def __init__(self, seed):
        self.seed = seed
    def draw(self, n):
        out = []
        for _ in range(n):
            self.seed = (1664525*self.seed+1013904223) & 0xffffffff
            out.append((self.seed>>8)%P)
        return np.array(out, dtype=np.int64)

def eliminate(A, n, full=False):
    A = np.asarray(A, dtype=np.int64).copy()
    rank, pivots = 0, []
    for j in range(n):
        candidates = np.flatnonzero(A[rank:,j])
        if not len(candidates):
            continue
        k = rank+int(candidates[0])
        A[[rank,k]] = A[[k,rank]]
        A[rank,j:] = A[rank,j:]*pow(int(A[rank,j]),-1,P)%P
        ids = np.arange(len(A)) if full else np.arange(rank+1,len(A))
        ids = ids[ids!=rank]
        ids = ids[A[ids,j]!=0]
        A[ids,j:] = (A[ids,j:]-A[ids,j,None]*A[rank,j:])%P
        pivots.append(j)
        rank += 1
        if rank == len(A):
            break
    return rank, A, pivots

def nullbasis(A,n):
    rank,R,pivots=eliminate(A,n,True)
    free=[j for j in range(n) if j not in pivots]
    K=np.zeros((n,len(free)),dtype=np.int64)
    K[free,np.arange(len(free))]=1
    K[pivots,:]=(-R[:rank,free])%P
    assert np.all((A@K)%P==0)
    return K

def build_pool(c):
    a,m,h,q,k,d,N=(c[s] for s in ("a","m","h","q","k","d","N"))
    H=h+2
    den=a+2*m-2
    assert m==2*q+h and (a*m*m+den-1)//den==a*q+k
    assert d==a*(a-2*h-2)+4*k and N==a*h*h-k*(a+2*h-2)
    assert 0<=k<=a and q*d-N==(a*q+k)*den-a*m*m
    gen=LCG(c["seed"])
    Y=gen.draw(k*h).reshape(k,h)
    Z=gen.draw(k*h).reshape(k,h)
    K=[]
    for i in range(a):
        rows=[np.outer(Y[t],Z[t]).ravel()%P for t in range(k)]
        if i<k:
            for j in range(h):
                v=np.zeros((h,h),dtype=np.int64);v[j,:]=Z[i];rows.append(v.ravel())
            for j in range(h):
                v=np.zeros((h,h),dtype=np.int64);v[:,j]=Y[i];rows.append(v.ravel())
        Ki=nullbasis(np.array(rows).reshape(-1,h*h),h*h)
        assert Ki.shape[1]==(c["n1"] if i<k else c["n0"])
        K.append(Ki)
    offs=np.cumsum([0]+[x.shape[1] for x in K]).tolist()
    assert offs[-1]==N
    border=[(i,j,l) for i in range(a) for j in range(H) for l in range(H) if j<2 or l<2]
    B=len(border)
    assert B==4*a*(h+1)
    bi,bj,bl=np.array(border).T
    pool=[]
    for _ in range(c["templates"]):
        f=gen.draw(a*(a+2*H)).reshape(a,a+2*H)
        rows=[]
        for t in range(a):
            x,y,z=f[t,:a],f[t,a:a+H],f[t,a+H:]
            for l in range(a):
                row=np.zeros(B+N,dtype=np.int64)
                row[:B]=(bi==l)*y[bj]*z[bl]%P
                row[B+offs[l]:B+offs[l+1]]=np.outer(y[2:],z[2:]).ravel()@K[l]%P
                rows.append(row)
            for l in range(H):
                row=np.zeros(B+N,dtype=np.int64)
                row[:B]=(bj==l)*x[bi]*z[bl]%P
                if l>=2:
                    for i in range(a):
                        row[B+offs[i]:B+offs[i+1]]=x[i]*(z[2:]@K[i].reshape(h,h,-1)[l-2,:,:]%P)%P
                rows.append(row)
            for l in range(H):
                row=np.zeros(B+N,dtype=np.int64)
                row[:B]=(bl==l)*x[bi]*y[bj]%P
                if l>=2:
                    for i in range(a):
                        row[B+offs[i]:B+offs[i+1]]=x[i]*(y[2:]@K[i].reshape(h,h,-1)[:,l-2,:]%P)%P
                rows.append(row)
        for t in range(k):
            for l in range(2):
                row=np.zeros(B+N,dtype=np.int64)
                ids=(bi==t)&(bj==l)&(bl>=2)
                row[:B][ids]=Z[t,bl[ids]-2]
                rows.append(row)
            for l in range(2):
                row=np.zeros(B+N,dtype=np.int64)
                ids=(bi==t)&(bl==l)&(bj>=2)
                row[:B][ids]=Y[t,bj[ids]-2]
                rows.append(row)
        rb,R,_=eliminate(rows,B)
        assert rb==B and np.all(R[rb:,:B]==0)
        rs,S,_=eliminate(R[rb:,B:],N)
        assert rs==d
        pool.append(S[:rs,:])
    return offs,pool

from bisect import bisect_right, bisect_left

def stream(off,pool,d):
    N=off[-1]
    W=[(off[bisect_right(off,j)-1],off[bisect_left(off,min(N,j+d))])
       for j in range(0,N,d)]
    pending=np.zeros((0,0),np.int64)
    prev_end=0
    max_cols=max_rows=departed=0
    for b,(l,r) in enumerate(W):
        assert prev_end>=l and prev_end<=r
        old=np.zeros((len(pending),r-l),np.int64)
        old[:,:prev_end-l]=pending
        M=np.concatenate([old,pool[b%len(pool)][:,l:r]],axis=0)
        end=W[b+1][0] if b+1<len(W) else N
        n=end-l
        rk,R,_=eliminate(M,n)
        assert rk==n,(b,rk,n)
        pending=R[rk:,n:]
        pending=pending[np.any(pending,axis=1)]
        pr,RR,_=eliminate(pending,r-end)
        pending=RR[:pr]
        prev_end=r
        departed+=n
        max_cols=max(max_cols,r-l)
        max_rows=max(max_rows,len(M))
    assert departed==N
    return dict(max_cols=max_cols,max_rows=max_rows,windows=len(W))

def main():
    data=json.loads(Path(__file__).with_name("audit.json").read_text())
    for c in data["profiles"]:
        off,pool=build_pool(c)
        got=stream(off,pool,c["d"])
        assert all(got[x]==c[x] for x in got),(c["a"],c["m"],got)
        print("OK",c["a"],c["m"],c["templates"],got,flush=True)
    print("ALL_OK",len(data["profiles"]),"profiles; arithmetic only, not Lean")

if __name__=="__main__":
    main()
