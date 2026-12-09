"""Exact arithmetic and direct finite-field checks for R2.H3. Requires NumPy."""
from hashlib import sha256
from itertools import product
import numpy as np

def ceildiv(x,y): return (x+y-1)//y

def seed(a,s): return a+s+3+(a-2)+a*(a-2)**2+a*s*s

def rank0(a,d,e): return ceildiv(a*d*e,a+d+e-2)

def degree(a,d,e):
    delta=a-2
    return max(0,ceildiv(d+e-delta,2),e-delta,d-delta)

def edges(a,D,r):
    out=[]
    if a%2==0:
        out=[(i,i+1) for _ in range(D) for i in range(0,a,2)]
    else:
        out=[(i,(i+1)%a) for _ in range(D//2) for i in range(a)]
        if D%2:
            out += [(i,i+1) for i in range(0,a-1,2)]+[(a-1,0)]
    assert len(out)==ceildiv(a*D,2) and len(out)<=r
    out += [(0,1)]*(r-len(out))
    deg=[0]*a
    for i,j in out:
        deg[i]+=1;deg[j]+=1
    assert min(deg)>=D
    return out

def data(shape,key):
    n=int(np.prod(shape)); vals=[]
    for i in range(n):
        h=sha256((key+':'+str(i)).encode()).digest()
        vals.append(int.from_bytes(h[:4],'big')%100003)
    return np.array(vals,dtype=np.int64).reshape(shape)

def rank(M,p):
    A=np.array(M,dtype=np.int64)%p; m,n=A.shape; k=0
    for j in range(n):
        ix=np.flatnonzero(A[k:,j])
        if not len(ix): continue
        i=k+int(ix[0]); A[[k,i]]=A[[i,k]]
        A[k,j:]=(A[k,j:]*pow(int(A[k,j]),-1,p))%p
        if k+1<m:
            nz=np.flatnonzero(A[k+1:,j])+k+1
            if len(nz): A[nz,j:]=(A[nz,j:]-A[nz,j,None]*A[k,j:])%p
        k+=1
        if k==m: break
    return k

def border_matrix(a,d,e,r):
    D=degree(a,d,e); E=edges(a,D,r); key=f'{a}:{d}:{e}:{r}'
    X=np.eye(a,dtype=np.int64)
    Y=np.column_stack((np.ones(a,dtype=np.int64),np.arange(1,a+1),data((a,d),key+':Y')))
    Z=np.column_stack((np.ones(a,dtype=np.int64),np.arange(1,a+1),data((a,e),key+':Z')))
    x=np.zeros((r,a),dtype=np.int64)
    for t,(i,j) in enumerate(E): x[t,i]=x[t,j]=1
    y=data((r,d),key+':y'); z=data((r,e),key+':z')
    coords=[(i,j,k) for i in range(a) for j in range(d+2) for k in range(e+2) if j<2 or k<2]
    ii,jj,kk=np.array(coords).T
    cols=[]
    for t in range(a):
        for i in range(a): cols.append((ii==i)*Y[t,jj]*Z[t,kk])
        for j in range(d+2): cols.append(X[t,ii]*(jj==j)*Z[t,kk])
        for k in range(e+2): cols.append(X[t,ii]*Y[t,jj]*(kk==k))
    for t in range(r):
        zv=np.concatenate((np.zeros(2,dtype=np.int64),z[t]))
        yv=np.concatenate((np.zeros(2,dtype=np.int64),y[t]))
        for j in range(2): cols.append(x[t,ii]*(jj==j)*zv[kk])
        for k in range(2): cols.append(x[t,ii]*yv[jj]*(kk==k))
    return np.column_stack(cols)

def main():
    a,s=3,10;d=seed(a,s);e=d+s;r=rank0(a,d,e)
    assert (d,e,r)==(320,330,487)
    assert a<=d and e<=(a-1)*(d-1) and d!=e and (a,s)!=(5,1)
    target=2*a*e; raw=2*r+a*(a+2+e); sharp=2*r+a*(a+e)
    assert target==1980 and raw==1979 and sharp==1973
    print(f'Exact H3 counterexample: a={a} s={s} d={d} e={e} r={r}; target={target} raw={raw} sharp={sharp}')
    # Verify the general obstruction and the constructive parity condition on finite controls.
    nbad=npass=0
    for a in range(3,101):
        for s in range(a+4,a+104):
            for d in (seed(a,s),seed(a,s)+1):
                e=d+s;r=rank0(a,d,e)
                assert e<=(a-1)*(d-1) and 2*r+a*(a+e)<2*a*e
                nbad+=1
        for s in range((a-2)%2,a-1,2):
            for d in (a,a+1,seed(a,s),seed(a,s)+1):
                e=d+s;r=rank0(a,d,e);D=degree(a,d,e)
                assert (d-D)+(e-D)<=a-2 and 2*r>=a*D and D<=d
                npass+=1
    print('integer controls: obstruction',nbad,'constructive',npass)
    # Fixed coefficients, no reseeding. A failure in a finite field is not a refutation over C.
    cases=[(3,3,4),(3,14,15),(4,4,4),(4,5,7),(4,43,45),(5,5,6),(5,6,9),(6,6,10),(7,8,11)]
    good=0; fail=0
    for a,d,e in cases:
        r=rank0(a,d,e); M=border_matrix(a,d,e,r); m,n=M.shape
        for p in (1009,1013):
            k=rank(M,p); print(f'GF({p}) a={a} d={d} e={e} r={r} matrix={m}x{n} rank={k}/{m}',flush=True)
            if k==m: good+=1
            else: fail+=1
    print(f'direct checks: {good} full, {fail} short')

if __name__=='__main__': main()
