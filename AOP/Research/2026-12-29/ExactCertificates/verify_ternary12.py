#!/usr/bin/env python3
"""Exact fixed ternary twelve-factor compressed AOP verification.
python3 verify_ternary12.py ternary12_certificate.json
Only fixed physical coordinates and fixed minor rows/columns are consumed.
"""
import itertools,json,sys,time
import numpy as np
p=7
omega=2

def require(b,msg):
    if not b:
        raise ValueError(msg)

def make_setup():
    m=3
    h=np.array([0,0,1],dtype=np.int64)
    H=np.array([v for v in itertools.product(range(3),repeat=m)
                if any(v) and next(t for t in v if t)==1 and tuple(v)!=tuple(h)],dtype=np.int64).T
    k=H.shape[1]
    L=H.copy()
    for u in ([1,0,0],[0,1,0]):
        a=np.array(u)
        b=(a+h)%3
        i=next(i for i in range(k) if np.array_equal(H[:,i],a))
        j=next(j for j in range(k) if np.array_equal(H[:,j],b))
        L[:,[i,j]]=L[:,[j,i]]
    require(np.all((L@H.T)%3==0),"L does not descend")
    piv=[next(i for i in range(k) if np.array_equal(H[:,i],v))
         for v in ([1,0,0],[0,1,0],[1,0,1])]
    B=H[:,piv]
    free=[j for j in range(k) if j not in piv]
    # Only 3x3: fixed pivot inverse by enumerating each target e_i over F_3.
    lookup={tuple((B@v)%3):v for v in itertools.product(range(3),repeat=3)}
    require(len(lookup)==27,"H pivot singular")
    inv=np.array([lookup[t] for t in ((1,0,0),(0,1,0),(0,0,1))],dtype=np.int64).T
    require(np.array_equal((B@inv)%3,np.eye(3,dtype=np.int64)),"wrong pivot inverse")
    M=3**len(free)
    X=(np.arange(M,dtype=np.int64)[:,None]//(3**np.arange(len(free)-1,-1,-1)))%3
    lat=(X@L[:,free].T)%3
    E=np.where((lat[:,0]==0)&(lat[:,1]==0)&(lat[:,2]!=0))[0]
    old=(lat==0).all(axis=1).sum()
    require((len(free), k, M, len(E), int(old))==(9,12,19683,1458,729),"wrong exact counts")
    A=[]
    for s in (h,2*h):
        x=np.zeros((M,k),dtype=np.int8)
        x[:,free]=X
        x[:,piv]=((s-X@H[:,free].T)@inv.T)%3
        require(np.all((x@H.T)%3 == s),"incorrect syndrome coordinates")
        A.append(x)
    # Verify projective feature images all distinct with one absent nonzero line.
    f={(0,0,0)}|{tuple((j*L[:,i])%3) for i in range(k) for j in (1,2)}
    require(f=={v for v in itertools.product(range(3),repeat=3)}-{(0,0,1),(0,0,2)},"wrong feature chart")
    return A,E

def fft(X):
    n=9
    y=X.reshape((3,)*n+(25,))
    for i in range(n):
        a,b,c=np.moveaxis(y,i,0)
        z=np.stack(((a+b+c)%p,(a+2*b+4*c)%p,(a+4*b+2*c)%p))
        y=np.moveaxis(z,0,i)
    return y.reshape((-1,25))

def project(point,A,E):
    out=[]
    point=np.asarray(point,dtype=np.int64)
    inv=np.array([[0]+[pow(int(x),-1,p) for x in row[1:]] for row in point])
    for x in A:
        f=point[np.arange(12),x]
        w=np.prod(f,axis=1)%p
        dx=(w[:,None,None]*inv[np.arange(12),x][:,:,None]*(x[:,:,None]==np.array([1,2])))%p
        vals=np.concatenate((w[:,None],dx.reshape((-1,24))),axis=1).astype(np.int16)
        out.append(fft(vals)[E])
    return np.concatenate(out,axis=0)

def check_proj(A,E,point,B):
    # Two deterministic columns/modes checked with a direct dot product.
    for aa,y in enumerate(A):
        for row,j in ((0,0),(7,13),(100,24)):
            v=E[row]
            digits=(v//(3**np.arange(8,-1,-1)))%3
            exponents=(np.arange(len(y))[:,None]//(3**np.arange(8,-1,-1)))%3
            coeff=np.array([1,2,4])[(exponents@digits)%3]
            f=np.asarray(point)[np.arange(12),y].copy()
            if j:
                i,z=divmod(j-1,2)
                f[:,i]=(y[:,i]==z+1)
            direct=int(np.sum(coeff*(np.prod(f,axis=1)%7))%7)
            require(B[aa*len(E)+row,j]==direct,"FFT/direct disagreement")


def verify_pivots(selected, pivots, block=64):
    """Independently eliminate fixed rows/columns with integer block updates; no search."""
    B=selected.astype(np.int16).copy()
    n=len(B)
    require(B.shape==(n,n) and len(pivots)==n,"square pivot chart required")
    ds=[1]
    for start in range(0,n,block):
        end=min(n,start+block)
        for j in range(start,end):
            u=int(B[j,j])
            require(u!=0 and u==pivots[j],f"pivot mismatch at {j}")
            ds.append(ds[-1]*u%p)
            B[j,j:]=(B[j,j:]*pow(u,-1,p))%p
            v=B[j+1:end,j:]; f=v[:,0,None].copy()
            v[:]=(v-f*B[j,j:])%p
        if end==n:
            break
        panel=B[end:,start:end].copy()
        L=np.empty(panel.shape,dtype=np.int32)
        for j in range(end-start):
            f=panel[:,j].copy()
            L[:,j]=f
            v=panel[:,j+1:]
            v[:]=(v-f[:,None]*B[start+j,start+j+1:end])%p
        # Integer dot product. Each nonnegative summand is <=36, with <=64 summands.
        delta=L@B[start:end,end:].astype(np.int32)
        B[end:,end:]=(B[end:,end:]-delta)%p
    return ds

def verify(cert):
    A,E=make_setup()
    P=cert["points"]; rr,cc=cert["rows"],cert["columns"]
    pp=cert["pivots"]
    require(len(P)==117 and all(len(y)==12 and all(len(t)==3 and t[0]==1
              and all(type(x) is int and 0 < x < 7 for x in t) for t in y) for y in P),"invalid fixed factors")
    require(len(rr)==len(cc)==len(pp)==2916 and len(set(rr))==len(set(cc))==2916
            and all(type(x)is int and 0<=x<2916 for x in rr)
            and all(type(x)is int and 0<=x<2925 for x in cc)
            and cc[:2900]==list(range(2900)) and all(type(x)is int and 0<x<7 for x in pp),"invalid minor")
    require(pow(omega,3,p)==1 and omega!=1,"root of unity is not primitive")
    Q=np.empty((2916,2925),dtype=np.int16)
    started=time.monotonic()
    for j,Y in enumerate(P):
        B=project(Y,A,E)
        if j in (0,116):
            check_proj(A,E,Y,B)
        Q[:,25*j:25*(j+1)]=B
    ds=verify_pivots(Q[np.ix_(rr,cc)],pp)
    require(ds[2900]==ds[2916]==1,"wrong determinant residues")
    print(f"literal 117 physical points; two 19683-row syndrome cosets, 2916 surviving quotient rows")
    print(f"floor: 2900-by-2900 minor det = {ds[2900]} mod 7; affine rank 531425 at s=21257")
    print(f"ceiling: 2916-by-2916 minor det = {ds[2916]} mod 7; affine rank 531441 at s=21258")
    print(f"PASS fixed integer block-pivot certificate, no pivot search, elapsed {time.monotonic()-started:.2f}s")

if __name__=="__main__":
    with open(sys.argv[1],encoding="utf-8") as f:
        verify(json.load(f))
