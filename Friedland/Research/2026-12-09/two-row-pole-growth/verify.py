"""Exact shared-factor certificates for odd-t residual-line receiver growth."""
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
        d=A[:,j].copy();d[k]=0;A=(A-d[:,None]*A[k])%p;k+=1;pv.append(j)
        if k==A.shape[0]:break
    return A,pv

def ker(M,p):
    A,pv=rr(M,p);fr=[i for i in range(A.shape[1]) if i not in pv];K=np.zeros((A.shape[1],len(fr)),dtype=np.int64)
    K[fr,np.arange(len(fr))]=1;K[pv,:]=-A[:len(pv),fr]%p
    assert not np.any(M@K%p)
    return K

def rank(M,p):return len(rr(M,p)[1])

def seed(a,b,n,p):
    t=3;r=(2*a*b-t*(a+b-2)-1)//2;L=a+b-2
    assert 2*a*b-t*L-2*r==1 and 3*(n+1)+1<=r
    key=f'pole-growth-seed:{a}:{b}:{n}'
    y=arr(key+':y',(r,a));z=arr(key+':z',(r,b));
    V=ker(np.einsum('ia,ib->iab',y,z).reshape(r,a*b),p);H=V.shape[1];assert H==a*b-r
    F=V.reshape(a,b,H)
    G=[np.concatenate([np.einsum('abh,b->ah',F,z[i]),np.einsum('abh,a->bh',F,y[i])],axis=0)%p for i in range(r)]
    M=[]
    for j in range(n+1):
        A,B,C=G[3*j:3*j+3]
        K=ker(np.block([[A,np.zeros_like(A)],[np.zeros_like(B),B],[C,C]]),p);assert K.shape[1]==1,(a,b,j,p,K.shape)
        if j<n:M.extend([G[-1]@K[:H]%p,G[-1]@K[H:]%p])
    R=rank(np.concatenate(M,axis=1),p)
    print('seed',a,b,'r',r,'n',n,'prime',p,'rank',R,'target',L,flush=True)
    return R==L

if __name__=='__main__':
 for a,b,n in [(6,7,7),(8,5,6),(4,13,8),(4,15,10)]:
    for p in (1009,1013):assert seed(a,b,n,p)

def small(a,b,c,p):
    D=a+b+c-2;r=(a*b*c+D-1)//D;n=c//2;k=r-3*n;L=a+b-2
    assert 1<=k<n and 2*a*b-3*L-2*r==1
    key=f'pole-growth-small:{a}:{b}:{c}'
    y=arr(key+':y',(r,a));z=arr(key+':z',(r,b))
    V=ker(np.einsum('ia,ib->iab',y,z).reshape(r,a*b),p);H=V.shape[1];assert H==a*b-r
    F=V.reshape(a,b,H)
    G=[np.concatenate([np.einsum('abh,b->ah',F,z[i]),np.einsum('abh,a->bh',F,y[i])],axis=0)%p for i in range(r)]
    X=arr(key+':mixed',(k,n,2)); M=[]
    for i in range(n):
        A,B,C=G[3*i:3*i+3];K=ker(np.block([[A,np.zeros_like(A)],[np.zeros_like(B),B],[C,C]]),p);assert K.shape[1]==1
        M.append(np.vstack([G[3*n+j]@((X[j,i,0]*K[:H]+X[j,i,1]*K[H:])%p)%p for j in range(k)]))
    assert rank(np.concatenate(M,axis=1),p)==n
    print('small',a,b,c,'r',r,'prime',p,'mixed rank',n,flush=True)

if __name__=='__main__':
    for a,b,c in [(4,7,8),(4,9,12),(5,6,10)]:
        for p in (1009,1013):small(a,b,c,p)

def pole_step(a,b,n,p):
    """One actual two-row extension. Fixed velocity and tails, no resampling."""
    r=(2*a*b-3*(a+b-2)-1)//2;L=a+b-2
    key=f'pole-growth-seed:{a}:{b}:{n}'
    y=arr(key+':y',(r,a));z=arr(key+':z',(r,b))
    V=ker(np.einsum('ia,ib->iab',y,z).reshape(r,a*b),p);H=V.shape[1]
    F=V.reshape(a,b,H)
    G=[np.concatenate([np.einsum('abh,b->ah',F,z[i]),np.einsum('abh,a->bh',F,y[i])],axis=0)%p for i in range(r)]
    normals=[]
    for j in range(n+1):
        A,B,C=G[3*j:3*j+3];K=ker(np.block([[A,np.zeros_like(A)],[np.zeros_like(B),B],[C,C]]),p);assert K.shape[1]==1
        normals.append(np.stack([(V@K[:H]).reshape(a,b),(V@K[H:]).reshape(a,b)])%p)
    E=b-2;target=3*n
    Z=arr(key+':newz',(2*E+1,b));Z[1]=z[target]-Z[0]
    vel=arr(key+':velocity',(b,));U=arr(key+':tail',(2*E+1,a))
    X=np.array([[1,0],[0,1],[1,1]],np.int64);I=np.eye(2,dtype=np.int64)
    Y=np.vstack([np.tile(I[0],(E,1)),np.tile(I[1],(E,1)),np.ones((1,2),np.int64)])
    def matrix(j,Zcur,Fcur):
        rows=[];rhs=[]
        for u in I:
            for x,zz in zip(X,z[3*j:3*j+3]):
                rows.append(np.einsum('i,j,k->ijk',u,x,zz).ravel());rhs.append(0)
        for yy,zz,uu in zip(Y,Zcur,U):
            for x in I:
                rows.append(np.einsum('i,j,k->ijk',yy,x,zz).ravel());rhs.append(-np.einsum('i,ijk,j,k',x,Fcur,uu,zz))
        return np.array(rows,dtype=np.int64)%p,np.array(rhs,dtype=np.int64)%p
    for j,Fcur in enumerate(normals):
        T,B=matrix(j,Z,Fcur)
        if j!=n:assert rank(T,p)==4*b,(j,a,b,p)
        else:
            K=ker(T,p);C=ker(T.T,p);assert K.shape==C.shape==(4*b,1)
            Z1=Z.copy();Z1[1]+=vel;T1,_=matrix(j,Z1,Fcur);dT=(T1-T)%p
            alpha=int((C.T@dT@K%p)[0,0]);beta=int((C.T@B%p)[0]);assert alpha and beta
            pole=(K[:,0]*(beta*pow(alpha,-1,p)%p)%p).reshape(2,2,b)
            assert rank(np.einsum('ijk,k->ij',pole,z[-1]),p)==2
            print('pole',a,b,p,'rank',4*b-1,'derivative',alpha,'rhs',beta,'gradient rank',2,flush=True)
    for tau in (1,2):
        Z1=Z.copy();Z1[1]+=tau*vel;M=[];Yall=np.vstack([np.c_[y,np.zeros((r,2),dtype=np.int64)],np.c_[U,Y]]);Zall=np.vstack([z,Z1])
        for j,Fcur in enumerate(normals):
            T,B=matrix(j,Z1,Fcur);Tred,piv=rr(np.c_[T,B],p);assert piv==list(range(4*b))
            new=Tred[:,-1].reshape(2,2,b).transpose(1,0,2)
            FF=np.concatenate([Fcur,new],axis=1)%p
            assert not np.any(np.einsum('ijk,lj,lk->li',FF,Yall,Zall)%p)
            for x,yy,zz in zip(X,y[3*j:3*j+3],z[3*j:3*j+3]):
                assert not np.any(np.einsum('i,ijk,k->j',x,FF,zz)%p)
                assert not np.any(np.einsum('i,ijk,j->k',x,FF,np.r_[yy,0,0])%p)
            M.append(np.c_[np.einsum('ijk,k->ij',FF,z[-1]),np.einsum('ijk,j->ik',FF,np.r_[y[-1],0,0])].T)
        assert rank(np.concatenate(M,axis=1),p)==L+2
        print('growth',a,b,p,'tau',tau,'aggregate',L+2,flush=True)

if __name__=='__main__':
    for a,b,n in [(6,7,7),(8,5,6),(4,13,8)]:
        for p in (1009,1013):pole_step(a,b,n,p)
