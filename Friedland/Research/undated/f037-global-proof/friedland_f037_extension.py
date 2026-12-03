#!/usr/bin/env python3
"""F037: exact witnesses for marked bases and a repeatable width increment.
A finite base AND extension, not extrapolation. No claim of full Friedland proof.
"""
import hashlib, json, argparse
from pathlib import Path
import numpy as np
from numba import njit
@njit(cache=True)
def rankmod(M,p,iv):
    M=M.copy();nr,nc=M.shape;k=0
    for j in range(nc):
        if k==nr:break
        i=k
        while i<nr and M[i,j]==0:i+=1
        if i==nr:continue
        for h in range(j,nc):M[k,h],M[i,h]=M[i,h],M[k,h]
        v=iv[M[k,j]]
        for h in range(j,nc):M[k,h]=M[k,h]*v%p
        for i in range(k+1,nr):
            v=M[i,j]
            if v:
                for h in range(j,nc):M[i,h]=(M[i,h]-v*M[k,h])%p
        k+=1
    return k

def kernel(M,p):
    M=M.copy()%p;nr,nc=M.shape;piv=[];k=0
    for j in range(nc):
        if k==nr:break
        ix=np.flatnonzero(M[k:,j])
        if not len(ix):continue
        i=k+int(ix[0]);M[[k,i]]=M[[i,k]]
        M[k,:]=M[k,:]*pow(int(M[k,j]),-1,p)%p
        v=M[:,j].copy();v[k]=0;M=(M-v[:,None]*M[k,:])%p
        piv.append(j);k+=1
    free=[j for j in range(nc) if j not in set(piv)];N=np.zeros((nc,len(free)),dtype=np.int64)
    for i,j in enumerate(free):N[j,i]=1;N[piv,i]=-M[:k,j]%p
    return N,k

def draw(a,b,r,seed,p):
    v=[int.from_bytes(hashlib.sha256(f'F037:{seed}:{i}'.encode()).digest()[:8],'big')%p for i in range(r*(a+b))]
    V=np.array(v,dtype=np.int64).reshape(r,a+b);return V[:,:a],V[:,a:]

def residual(a,n,spaces,x,y,p):
    R=len(x);D=sum(V.shape[1] for V in spaces);M=np.zeros((n*R,D),dtype=np.int64);k=0
    for j,V in enumerate(spaces):
        d=V.shape[1];M[:,k:k+d]=(np.einsum('ri,ikq->rkq',x,V.reshape(a,n,d))*y[:,j,None,None]).reshape(n*R,d)%p;k+=d
    return M

def original(a,b,n,x,y,z,p):
    r=len(x);M=np.zeros((a,b,n,r*(a+b+n)),dtype=np.int64)
    for t in range(r):
        off=t*(a+b+n)
        for i in range(a):M[i,:,:,off+i]=y[t,:,None]*z[t,None,:]%p
        for j in range(b):M[:,j,:,off+a+j]=x[t,:,None]*z[t,None,:]%p
        for l in range(n):M[:,:,l,off+a+b+l]=x[t,:,None]*y[t,None,:]%p
    return M.reshape(a*b*n,-1)

def hash_matrix(M):return hashlib.sha256(M.astype('<i8').tobytes()).hexdigest()
def check(a,n,m,b,r,p,full):
    iv=np.array([0]+[pow(i,-1,p) for i in range(1,p)],dtype=np.int64)
    assert m<=b and m<=r
    d=a*n-m;q=d-(a+n-2);width=6;extra=width*d//n;assert extra*n==width*d
    for attempt in range(1,31):
        seed=f'{a}:{n}:{m}:{b}:{r}:{attempt}:{p}'
        x,z=draw(a,n,m,seed+'marks',p);W=(x[:,:,None]*z[:,None,:]).reshape(m,a*n)%p
        U,k=kernel(W,p)
        if k!=m:continue
        V=U.reshape(a,n,d);Ns=[]
        for j in range(m):
            C=np.concatenate([np.einsum('i,ikq->kq',x[j],V),np.einsum('k,ikq->iq',z[j],V)],axis=0)%p
            N,_=kernel(C,p);Ns.append(U@N%p)
        if any(N.shape[1]!=q for N in Ns):continue
        xx,yy=draw(a,b,r-m,seed+'base',p);R=residual(a,n,Ns+[U]*(b-m),xx,yy,p)
        gx,gy=draw(a,width,extra,seed+'growth',p);G=residual(a,n,[U]*width,gx,gy,p)
        rb=rankmod(R,p,iv);rg=rankmod(G,p,iv)
        if rb==R.shape[1] and rg==G.shape[1]:break
    else:raise AssertionError(('failed',a,n,m,b,r,p))
    print('BASE',a,n,m,b,r,p,'attempt',attempt,'dim U',d,'dim N',q,'residual',R.shape,'rank',rb,'GROWTH',G.shape,'rank',rg,flush=True)
    print('HASH',hash_matrix(R),hash_matrix(G),flush=True)
    # Independent rank calculation (RREF rather than forward elimination).
    assert kernel(R,p)[1]==rb and kernel(G,p)[1]==rg
    if full:
        y=np.zeros((m,b),dtype=np.int64);y[:,:m]=np.eye(m,dtype=np.int64)
        J=original(a,b,n,np.concatenate([x,xx]),np.concatenate([y,yy]),np.concatenate([z,np.zeros((r-m,n),dtype=np.int64)]),p)
        rk=rankmod(J,p,iv);assert rk==a*b*n
        print('ORIGINAL_BASE',J.shape,'rank',rk,'hash',hash_matrix(J),flush=True)
        # Direct external-column equations, independent of the annihilator basis.
        T=np.zeros((m*width+n*extra,a*width*n),dtype=np.int64)
        for j in range(width):
            T[j*m:(j+1)*m,j*a*n:(j+1)*a*n]=W
            for t in range(extra):
                for k in range(n):T[m*width+t*n+k,j*a*n+k:j*a*n+a*n:n]=gx[t]*gy[t,j]%p
        rr=rankmod(T,p,iv);assert rr==a*width*n
        print('ORIGINAL_GROWTH',T.shape,'rank',rr,'hash',hash_matrix(T),flush=True)
    return dict(a=a,n=n,m=m,b=b,r=r,p=p,attempt=attempt,seed=seed,marked_x=x.tolist(),marked_z=z.tolist(),base_dummy_x=xx.tolist(),base_dummy_y=yy.tolist(),growth_dummy_x=gx.tolist(),growth_dummy_y=gy.tolist(),base_residual_shape=list(R.shape),growth_shape=list(G.shape),base_hash=hash_matrix(R),growth_hash=hash_matrix(G))
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--prime',type=int,default=1009);ap.add_argument('--full',action='store_true');o=ap.parse_args()
    cases=[(5,6,20,30,40),(5,9,30,36,50),(6,6,25,50,75)]
    results=[check(*f,o.prime,o.full) for f in cases]
    out=Path(__file__).with_name(f'F037_extension_certificates_GF{o.prime}.json');out.write_text(json.dumps(results,sort_keys=True,separators=(',',':'))+'\n');print('SAVED',out,hashlib.sha256(out.read_bytes()).hexdigest())
