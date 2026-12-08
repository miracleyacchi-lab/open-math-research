"""Base systems for rational-density grids, exact GF(2) or GF(1009) ranks."""
from random import Random
import sys

def blocks(b,n):
    d=n+b%n
    return [d]+[n]*((b-d)//n)
def cases(u,n):
    h=n-u; L=n*h; reps={}
    for b in range(n,L+2*n):
        for p in set(blocks(b,n)):reps.setdefault((b%L,p),b)
    return sorted(set((b,c,p,q) for (_,p),b in reps.items() for (_,q),c in reps.items() if b<=c and u*(b+c-2)%h==0))
def counts(u,n,b,c,p,q):
    s=lambda x,y:(u*x*y+n-1)//n
    a=u*(b+c-2)//(n-u); r=s(p,q)
    return a,r,sum(s(p,w) for w in blocks(c,n))-r,sum(s(w,q) for w in blocks(b,n))-r

def rank2(a,p,q,r,ny,nz,seed):
    rng=Random(seed); piv={}
    def v(d):return rng.randrange(1,1<<d)
    def bits(x):
        while x:
            y=x&-x;yield y.bit_length()-1;x^=y
    def pair(x,y,d):
        return sum(y<<(i*d) for i in bits(x))
    def put(x):
        while x:
            k=x.bit_length()-1
            if k not in piv:piv[k]=x;return
            x^=piv[k]
    def row(x,y):
        xy=pair(x,y,p)
        for k in range(q):put(pair(xy,1<<k,q))
    def col(x,z):
        xz=pair(x,z,p*q)
        for j in range(p):put(xz<<(j*q))
    for _ in range(r):
        x,y,z=v(a),v(p),v(q);yz=pair(y,z,q)
        for i in range(a):put(yz<<(i*p*q))
        row(x,y);col(x,z)
    for _ in range(ny):row(v(a),v(p))
    for _ in range(nz):col(v(a),v(q))
    return len(piv)

def rank_prime(a,p,q,r,ny,nz,seed,P=1009):
    import numpy as np
    rng=Random(seed)
    def v(d):return np.array([rng.randrange(1,P) for _ in range(d)],dtype=np.int64)
    def outer(x,y,z):return np.einsum('i,j,k->ijk',x,y,z).ravel()%P
    ea,eb,ec=(np.eye(d,dtype=np.int64) for d in (a,p,q)); out=[]
    for _ in range(r):
        x,y,z=v(a),v(p),v(q)
        out.extend(outer(e,y,z) for e in ea);out.extend(outer(x,e,z) for e in eb);out.extend(outer(x,y,e) for e in ec)
    for _ in range(ny):
        x,y=v(a),v(p);out.extend(outer(x,y,e) for e in ec)
    for _ in range(nz):
        x,z=v(a),v(q);out.extend(outer(x,e,z) for e in eb)
    # Exact arithmetic using binary64 for bounded integer dot products.
    # At most 64 products <P^2, far below 2^53; all operands integral.
    M=np.array(out,dtype=np.float64); nr,nc=M.shape; rr=0; j=0
    while rr<nr and j<nc:
        start=rr; js=j; cols=[]
        while j<nc and rr<nr and rr-start<64:
            # compute the current pivot column of the unupdated lower block
            if rr>start:
                M[rr:,j]=(M[rr:,j]-M[rr:,cols]@M[start:rr,j])%P
            inds=np.flatnonzero(M[rr:,j]);
            if not len(inds):j+=1;continue
            k=rr+int(inds[0]);M[[rr,k]]=M[[k,rr]]
            if rr>start:M[rr,j+1:]=(M[rr,j+1:]-M[rr,cols]@M[start:rr,j+1:])%P
            M[rr,j:]=(M[rr,j:]*pow(int(M[rr,j]),-1,P))%P
            cols.append(j);rr+=1;j+=1
        if rr>start and rr<nr and j<nc:M[rr:,j:]=(M[rr:,j:]-M[rr:,cols]@M[start:rr,j:])%P
    return rr

if __name__=='__main__':
    u,n=map(int,sys.argv[1:3]); fails=[]; hist={}; C=cases(u,n)
    for b,c,p,q in C:
        a,r,ny,nz=counts(u,n,b,c,p,q); target=a*p*q
        R=rank2(a,p,q,r,ny,nz,0); seed=0; P=2
        if R!=target:
            # Use odd characteristic directly; first validate independent small matrix implementation.
            P=1009;R=rank_prime(a,p,q,r,ny,nz,0,P)
        if R!=target:
            seed=1; R=rank_prime(a,p,q,r,ny,nz,seed,P)
        hist[P]=hist.get(P,0)+1
        if R!=target:fails.append((b,c,p,q,R,target))
        print(u,n,b,c,p,q,a,r,ny,nz,P,seed,R,target,flush=True)
    print('SUMMARY',len(C),hist,'FAILURES',fails,flush=True)
