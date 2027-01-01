#!/usr/bin/env python3
"""Deterministically build and test one integer specialization for each literal.
Derived from literal-anchor-packet-unification/verify.py. All operations use
exact residues, and the only rank comparison across heads uses one stack.
"""
import ast, re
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

def witness(c):
    a,m,h,q,k,d,N=(c[s] for s in ("a","m","h","q","k","d","N"))
    H=h+2
    den=a+2*m-2
    assert m==2*q+h and (a*m*m+den-1)//den==a*q+k
    assert d==a*(a-2*h-2)+4*k and N==a*h*h-k*(a+2*h-2)
    assert 0<=k<=a and q*d-N==(a*q+k)*den-a*m*m
    assert 2<=a and q>0 and 1<=h and k<=a
    assert (4*a*(h+1),h*h-k,h*h-k-2*(h-1))==(c["border"],c["n0"],c["n1"])
    gen=LCG(c["seed"])
    assert 1009**3 * (N+4*a*(h+1)+a*a) < 2**62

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

    # Coordinates in K_i scale by the i-th first-factor multiplier.
    w=1+LCG(c["scale"]).draw(q*a).reshape(q,a)%1008
    stack=np.concatenate([pool[j%len(pool)]*np.repeat(w[j],np.diff(offs))[None,:]%P
                          for j in range(q)],axis=0)
    rank,_,_=eliminate(stack,N)
    return rank

def cases():
    base = Path(__file__).resolve().parent
    raw = json.loads((base/"inputs.json").read_text())
    lookup = [tuple(row[:2]) for row in raw]
    assert len(lookup)==len(set(lookup))==107
    original = Path("Friedland/Workstreams/SQUARE-H2/2026-12-13/complete-coverage/CompleteCoverage.lean")
    if not original.exists():
        original = base.parent/"base/SquareNew.lean"
    table=original.read_text()
    assert lookup==ast.literal_eval(re.search(r"(?m)^def literal .*:= #(.+)$",table)[1])
    for a,m,h,seed in raw:
        q=(m-h)//2
        r=(a*m*m+a+2*m-3)//(a+2*m-2)
        k=r-a*q
        d=a*(a-2*h-2)+4*k
        N=a*h*h-k*(a+2*h-2)
        L=(h*h-k+d-1)//d
        assert d>0 and N>0 and 1<=L<=q
        yield dict(a=a,m=m,h=h,q=q,k=k,d=d,N=N,seed=seed,
            templates=L, n0=h*h-k,n1=h*h-k-2*(h-1),border=4*a*(h+1),scale=173)

def main():
    if not __debug__:
        raise RuntimeError("Verification requires assertions")
    assert all(P%i for i in range(2,32))
    heads=templates=total=0
    for i,c in enumerate(cases()):
        n=witness(c)
        assert n == c["N"], (i,c,n)
        heads+=c["q"]
        templates+=c["templates"]
        total+=n
        print("PASS",i,c["a"],c["m"],n,c["N"],c["templates"],flush=True)
    print("ALL_OK",i+1,"heads",heads,"templates",templates,"columns",total)

if __name__=="__main__": main()
