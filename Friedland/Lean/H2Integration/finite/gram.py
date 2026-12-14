"""Direct Gram/Schur specialization of the original square heads, modulo 1009.
Run with NumPy and a copy of verify107.py. One BLAS thread recommended.
"""
import numpy as np
from verify107 import cases,LCG,P
class Singular(Exception): pass
def mul(x,y):
    assert x.shape[1]==y.shape[0] and x.shape[1]*P*P<2**52
    return (x@y)%P
def basic(a):
    n=len(a)
    x=np.hstack((a,np.eye(n)))
    for j in range(n):
        nz=np.flatnonzero(x[j:,j])
        if not len(nz):raise Singular
        k=j+nz[0]
        if k!=j:x[[j,k]]=x[[k,j]]
        x[j]=(x[j]*pow(int(x[j,j]),-1,P))%P
        y=x[:,j].copy()
        y[j]=0
        x=(x-y[:,None]*x[j])%P
    return x[:,n:]
def inv(a):
    if len(a)<=32:return basic(a)
    t=len(a)//2
    try:g=inv(a[:t,:t])
    except Singular:return basic(a)
    u=mul(g,a[:t,t:])
    v=mul(a[t:,:t],g)
    w=inv((a[t:,t:]-mul(a[t:,:t],u))%P)
    uw=mul(u,w)
    return np.block([[(g+mul(uw,v))%P,(-uw)%P],[(-mul(w,v))%P,w]])
def checked(a):
    v=inv(a)
    assert np.array_equal(mul(a,v),np.eye(len(a)))
    return v
def specialize(c,shift=0):
    a,h,k,q,m,L=[c[key] for key in ['a','h','k','q','m','templates']]
    H=h+2
    gen=LCG(c['seed'])
    y,z=[gen.draw(k*h).reshape(k,h) for _ in range(2)]
    G=np.zeros((a*h*h,a*h*h))
    for i in range(a):
        u=[np.outer(y[j],z[j]).ravel() for j in range(k)]
        if i<k:
            for v in np.eye(h):u.extend([np.outer(v,z[i]).ravel(),np.outer(y[i],v).ravel()])
        if u:
            C=np.array(u,dtype=float)%P
            l=slice(i*h*h,(i+1)*h*h)
            G[l,l]=mul(C.T,C)
    weights=1+LCG(173).draw(q*a).reshape(q,a)%1008
    I=np.eye(a)
    J=np.eye(H)
    def row(x,y,z):return np.einsum('i,j,k->ijk',x,y,z).ravel()
    mask=np.fromfunction(lambda i,j,l:(j<2)|(l<2),(a,H,H)).ravel()
    for j in range(L):
        points=gen.draw(a*(a+2*H)).reshape(a,-1)
        rows=[]
        for x0 in points:
            x1,y1,z1=np.split(x0,[a,a+H])
            rows.extend(row(i,y1,z1) for i in I)
            rows.extend(row(x1,i,z1) for i in J)
            rows.extend(row(x1,y1,i) for i in J)
        for i in range(k):
            rows.extend(row(I[i],d,np.r_[0,0,z[i]]) for d in J[:2])
            rows.extend(row(I[i],np.r_[0,0,y[i]],d) for d in J[:2])
        M=np.array(rows,dtype=float)%P
        if shift: M=(M*((np.arange(len(M))+shift)%P)[:,None])%P
        B,E=M[:,mask],M[:,~mask]
        assert B.shape[1]==4*a*(h+1)
        try:U=checked(mul(B.T,B))
        except Singular:raise ValueError(('border',a,m,j))
        R=mul(B.T,E)
        S=(mul(E.T,E)-mul(R.T,mul(U,R)))%P
        W=weights[j::L].astype(float)
        G=(G+S*np.repeat(np.repeat(mul(W.T,W),h*h,axis=0),h*h,axis=1))%P
    try:checked(G)
    except Singular:raise ValueError(('common',a,m))
    return len(G)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    total=t=0
    for i,c in enumerate(cases()):
        try:n=specialize(c,{(9,217):1,(13,36):1,(11,441):2}.get((c["a"],c["m"]),0))
        except ValueError as e:print('FAILED',i,e,flush=True);continue
        print(i,c['a'],c['m'],c['templates'],n,flush=True)
        total+=1
        t+=c['templates']
    print('VERIFIED',total,t)
    assert total==107 and t==283
