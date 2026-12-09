"""Exact simultaneous two-spare-plane pole growth. No rank-dependent sampling.
Requires Python 3 and numpy. All factors shared. Fixed integer fixtures at both primes.
"""
import hashlib
import numpy as np

def arr(key,shape):
    return np.array([1+int.from_bytes(hashlib.sha256((key+':'+str(i)).encode()).digest()[:8],'big')%997 for i in range(np.prod(shape))],dtype=np.int64).reshape(shape)

def rr(M,p):
    A=np.array(M,dtype=np.int64,copy=True)%p;k=0;pv=[]
    for j in range(A.shape[1]):
        h=np.flatnonzero(A[k:,j])
        if not h.size:continue
        i=k+int(h[0]);A[[k,i]]=A[[i,k]];A[k]=A[k]*pow(int(A[k,j]),-1,p)%p
        v=A[:,j].copy();v[k]=0;A=(A-v[:,None]*A[k])%p;k+=1;pv.append(j)
        if k==A.shape[0]:break
    return A,pv

def ker(M,p):
    A,pv=rr(M,p);free=[i for i in range(A.shape[1]) if i not in pv];K=np.zeros((A.shape[1],len(free)),dtype=np.int64)
    K[free,np.arange(len(free))]=1;K[pv,:]=-A[:len(pv),free]%p
    assert not np.any(np.asarray(M,dtype=np.int64)%p@K%p)
    return K

def rank(M,p):return len(rr(M,p)[1])

def grad(F,y,z,x,p):
    return np.concatenate([np.einsum('i,diab,b->ad',x,F,z),np.einsum('i,diab,a->bd',x,F,y)],axis=0)%p

def normals(y,z,t,d,n,p):
    r,a=y.shape;b=z.shape[1]
    V=ker(np.einsum('ia,ib->iab',y,z).reshape(r,a*b),p);H=V.shape[1];assert H==a*b-r
    F=V.reshape(a,b,H)
    G=[np.concatenate([np.einsum('abh,b->ah',F,z[i]),np.einsum('abh,a->bh',F,y[i])],axis=0)%p for i in range(r)]
    X=np.c_[np.ones(t,np.int64),np.arange(1,t+1,dtype=np.int64)]
    out=[]
    for i in range(n):
        T=np.concatenate([np.concatenate([x[0]*G[i*t+j],x[1]*G[i*t+j]],axis=1) for j,x in enumerate(X)],axis=0)
        K=ker(T,p);assert K.shape[1]==d,(a,b,t,d,i,p,K.shape)
        out.append(np.stack([(V@K[:H]%p).T.reshape(d,a,b),(V@K[H:]%p).T.reshape(d,a,b)],axis=1))
    return out

def case(t,d,a,b,n,p):
    L=a+b-2;assert (t*L+d)%2==0
    r=a*b-(t*L+d)//2;assert t*(n+2)+1<=r and n*d<=L
    key=f'odd-double-pole-v1:{t}:{d}:{a}:{b}:{n}'
    y=arr(key+':y',(r,a));z=arr(key+':z',(r,b));X=np.c_[np.ones(t,np.int64),np.arange(1,t+1,dtype=np.int64)]
    x0=np.array([1,t+1],np.int64);I=np.eye(2,dtype=np.int64);receiver=r-1;N=normals(y,z,t,d,n+2,p)
    assert rank(np.concatenate([grad(F,y[receiver],z[receiver],x0,p) for F in N[:n]],axis=1),p)==n*d
    E=b-(t+1)//2;count=2*E+1
    Z=arr(key+':v',(d,count,b));U=arr(key+':u',(d,count,a));vel=arr(key+':vel',(d,2,b))
    Z[:,1]=z[n*t]-Z[:,0];Z[:,E+1]=z[(n+1)*t]-Z[:,E]
    Y=np.vstack([np.tile(I[0],(E,1)),np.tile(I[1],(E,1)),np.ones((1,2),np.int64)])
    def matrix(i,l,Zcur,F):
        rows=[];B=[]
        for u in I:
            for x,zz in zip(X,z[i*t:i*t+t]):
                rows.append(np.einsum('i,j,k->ijk',u,x,zz).ravel());B.append(np.zeros(d,np.int64))
        for yy,zz,uu in zip(Y,Zcur[l],U[l]):
            for x in I:
                rows.append(np.einsum('i,j,k->ijk',yy,x,zz).ravel());B.append(-np.einsum('i,diab,a,b->d',x,F,uu,zz))
        return np.array(rows,dtype=np.int64)%p,np.array(B,dtype=np.int64)%p
    Zvel=np.zeros_like(Z);Zvel[:,1]=vel[:,0];Zvel[:,E+1]=vel[:,1]
    coeff=[[],[]];poleblocks=[]
    for l in range(d):
        out=[];directions=[]
        for i,F in enumerate(N):
            T,B=matrix(i,l,Z,F)
            if i<n:assert rank(T,p)==4*b,(t,d,a,b,l,i,p,'regular')
            else:
                K,C=ker(T,p),ker(T.T,p);assert K.shape==C.shape==(4*b,1),(t,d,a,b,l,i,p,K.shape,C.shape)
                T1,_=matrix(i,l,Z+Zvel,F);alpha=int((C.T@((T1-T)%p)@K%p)[0,0]);assert alpha,(t,d,a,b,l,i,p,"derivative zero")
                beta=(C.T@B%p).reshape(d);H=K[:,0].reshape(2,2,b)
                w=np.einsum('i,uib,b->u',x0,H,z[receiver])%p
                coeff[i-n].append(beta);directions.append(w)
                out.append(np.outer(w,beta)*pow(alpha,-1,p)%p)
        assert rank(np.array(directions).T,p)==2,(t,d,a,b,l,p,'pole directions')
        poleblocks.append(np.concatenate(out,axis=1))
    for C in coeff:assert rank(np.array(C),p)==d
    assert rank(np.vstack(poleblocks),p)==2*d
    print('poles',t,d,a,b,n,p,'rank',2*d,flush=True)
    for tau in (1,2):
        Z1=Z+tau*Zvel;M=[];Ynew=np.zeros((d*count,2*d),np.int64)
        for l in range(d):Ynew[l*count:(l+1)*count,2*l:2*l+2]=Y
        Yall=np.vstack([np.c_[y,np.zeros((r,2*d),np.int64)],np.c_[U.reshape(d*count,a),Ynew]])
        Zall=np.vstack([z,Z1.reshape(d*count,b)])
        for i,F in enumerate(N):
            new=[]
            for l in range(d):
                T,B=matrix(i,l,Z1,F);R,piv=rr(np.c_[T,B],p);assert piv==list(range(4*b)),(t,d,a,b,p,tau,l,i)
                new.append(R[:,-d:].T.reshape(d,2,2,b).transpose(0,2,1,3))
            FF=np.concatenate([F,np.concatenate(new,axis=2)],axis=2)%p
            assert not np.any(np.einsum('diab,ja,jb->dji',FF,Yall,Zall)%p)
            for x,yy,zz in zip(X,Yall[i*t:i*t+t],Zall[i*t:i*t+t]):
                assert not np.any(np.einsum('i,diab,b->da',x,FF,zz)%p)
                assert not np.any(np.einsum('i,diab,a->db',x,FF,yy)%p)
            M.append(grad(FF,Yall[receiver],z[receiver],x0,p))
        assert rank(np.concatenate(M,axis=1),p)==(n+2)*d,(t,d,a,b,p,tau)
        print('extension',t,d,a,b,n,p,tau,'rank',(n+2)*d,flush=True)

if __name__=='__main__':
    for t,d,a,b,n in [(3,3,5,6,1),(3,5,5,6,1),(5,3,7,8,1),(5,7,7,8,1),(7,9,9,10,1),(3,4,6,6,1),(5,4,8,8,1)]:
        for p in (1009,1013):
            try:case(t,d,a,b,n,p)
            except AssertionError as e:print("FIXTURE STOP",t,d,a,b,n,p,repr(e),flush=True)
    count=0
    for a in range(25,1000,2):
        for d in range(3,a//8+1,4):
            t=a-2;k=(d+1)//2;m=((a-2)**2+2*d+1)//4;p=m//2;L=a+m-2;D=L+m;r=p*t+k
            assert m%2==0 and m>=a and 1<=k<p
            assert (r-1)*D<a*m*m<=r*D
            assert 2*a*m-t*L-2*r==d
            n=1+2*((m-a-1)//(2*d))
            assert k*n>=p
            count+=1
    print('family arithmetic',count,flush=True)
