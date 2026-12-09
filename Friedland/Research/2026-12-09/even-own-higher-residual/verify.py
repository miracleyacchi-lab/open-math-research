"""Exact checks of even-own higher-residual pole growth. NumPy, no rank retries."""
import hashlib
import numpy as np

def arr(key,shape):
    return np.array([1+int.from_bytes(hashlib.sha256((key+':'+str(i)).encode()).digest()[:8],'big')%997 for i in range(np.prod(shape))],dtype=np.int64).reshape(shape)

def rr(M,p):
    A=np.array(M,dtype=np.int64,copy=True)%p;k=0;pv=[]
    for j in range(A.shape[1]):
        h=np.flatnonzero(A[k:,j])
        if not h.size:continue
        i=k+int(h[0]);A[[i,k]]=A[[k,i]];A[k]=A[k]*pow(int(A[k,j]),-1,p)%p
        d=A[:,j].copy();d[k]=0;A=(A-d[:,None]*A[k])%p;k+=1;pv.append(j)
        if k==A.shape[0]:break
    return A,pv

def ker(M,p):
    A,pv=rr(M,p);fr=[i for i in range(A.shape[1]) if i not in pv];K=np.zeros((A.shape[1],len(fr)),dtype=np.int64)
    K[fr,np.arange(len(fr))]=1;K[pv,:]=-A[:len(pv),fr]%p
    assert not np.any(np.asarray(M,dtype=np.int64)%p@K%p)
    return K

def rank(M,p):return len(rr(M,p)[1])

def normals(y,z,t,d,n,p):
    r,a=y.shape;b=z.shape[1]
    V=ker(np.einsum('ia,ib->iab',y,z).reshape(r,a*b),p);H=V.shape[1];assert H==a*b-r
    F=V.reshape(a,b,H)
    G=[np.concatenate([np.einsum('abh,b->ah',F,z[i]),np.einsum('abh,a->bh',F,y[i])],axis=0)%p for i in range(r)]
    X=np.c_[np.ones(t,dtype=np.int64),np.arange(1,t+1,dtype=np.int64)]
    out=[]
    for i in range(n):
        T=np.concatenate([np.concatenate([x[0]*G[i*t+j],x[1]*G[i*t+j]],axis=1) for j,x in enumerate(X)],axis=0)
        K=ker(T,p);assert K.shape[1]==d,(a,b,t,d,i,p,K.shape)
        F0=(V@K[:H]%p).T.reshape(d,a,b);F1=(V@K[H:]%p).T.reshape(d,a,b)
        out.append(np.stack([F0,F1],axis=1))
    return out

def grad(F,y0,z0,x,p):
    return np.concatenate([np.einsum('i,diab,b->ad',x,F,z0),np.einsum('i,diab,a->bd',x,F,y0)],axis=0)%p

def pole_case(t,d,a,b,n,p):
    r=a*b-t*(a+b-2)//2-d//2;assert t*(a+b-2)%2==d%2==0
    assert t*(n+1)+1<=r and n*d<=a+b-2
    key=f'even-pole-v1:{t}:{d}:{a}:{b}:{n}'
    y=arr(key+':y',(r,a));z=arr(key+':z',(r,b));X=np.c_[np.ones(t,np.int64),np.arange(1,t+1,dtype=np.int64)]
    x0=np.array([1,t+1],np.int64);I=np.eye(2,dtype=np.int64);receiver=r-1;N=normals(y,z,t,d,n+1,p)
    assert rank(np.concatenate([grad(F,y[receiver],z[receiver],x0,p) for F in N[:n]],axis=1),p)==n*d
    E=b-t//2; Z=arr(key+':v',(d,E,b));U=arr(key+':u',(d,E,a));vel=arr(key+':vel',(d,b));Z[:,1]=z[n*t]-Z[:,0]
    def matrix(i,l,Zcur,F):
        rows=[np.outer(x,zz).ravel() for x,zz in zip(X,z[i*t:i*t+t])]
        B=[np.zeros(d,np.int64) for _ in range(t)]
        for v,u in zip(Zcur[l],U[l]):
            for x in I:
                rows.append(np.outer(x,v).ravel());B.append(-np.einsum('i,diab,a,b->d',x,F,u,v))
        return np.array(rows,dtype=np.int64)%p,np.array(B,dtype=np.int64)%p
    poles=[]
    for l in range(d):
        for i,F in enumerate(N):
            T,B=matrix(i,l,Z,F)
            if i<n:assert rank(T,p)==2*b,(t,d,a,b,l,i,p,'regular')
            else:
                K,C=ker(T,p),ker(T.T,p);assert K.shape==C.shape==(2*b,1),(t,d,a,b,l,p,K.shape,C.shape)
                Z1=Z.copy();Z1[l,1]+=vel[l];T1,_=matrix(i,l,Z1,F);alpha=int((C.T@((T1-T)%p)@K%p)[0,0]);assert alpha
                bet=(C.T@B%p).reshape(d);coef=(np.einsum('i,ib,b->',x0,K[:,0].reshape(2,b),z[receiver])%p)*pow(alpha,-1,p)%p
                poles.append(coef*bet%p)
    assert rank(np.array(poles),p)==d,(t,d,a,b,p,'poles')
    print('pole',t,d,a,b,'n',n,'prime',p,'rank',d,flush=True)
    for tau in (1,2):
        Z1=Z.copy();Z1[:,1]+=tau*vel
        Yall=np.vstack([np.c_[y,np.zeros((r,d),np.int64)],np.c_[U.reshape(d*E,a),np.repeat(np.eye(d,dtype=np.int64),E,axis=0)]])
        Zall=np.vstack([z,Z1.reshape(d*E,b)])
        out=[]
        for i,F in enumerate(N):
            new=[]
            for l in range(d):
                T,B=matrix(i,l,Z1,F);R,piv=rr(np.c_[T,B],p);assert piv==list(range(2*b)),(t,d,a,b,p,tau,l,i)
                new.append(R[:,-d:].T.reshape(d,2,b))
            FF=np.concatenate([F,np.stack(new,axis=2)],axis=2)%p
            assert not np.any(np.einsum('diab,ja,jb->dji',FF,Yall,Zall)%p)
            for x,yy,zz in zip(X,Yall[i*t:i*t+t],Zall[i*t:i*t+t]):
                assert not np.any(np.einsum('i,diab,b->da',x,FF,zz)%p)
                assert not np.any(np.einsum('i,diab,a->db',x,FF,yy)%p)
            out.append(grad(FF,Yall[receiver],z[receiver],x0,p))
        assert rank(np.concatenate(out,axis=1),p)==(n+1)*d,(t,d,a,b,p,tau)
        print('growth',t,d,a,b,'n',n,'prime',p,'tau',tau,'rank',(n+1)*d,flush=True)

def grouped_square(a,m,p):
    D=a+2*m-2;r=(a*m*m+D-1)//D;q=m//2;t,k=divmod(r,q);d=2*a*m-t*(a+m-2)-2*r
    assert d==2 and k==2
    key=f'even-pole-square:{a}:{m}';y=arr(key+':y',(r,a));z=arr(key+':z',(r,m))
    N=normals(y,z,t,d,q,p);M=[[],[]];x0=np.array([1,t+1],np.int64)
    for i,F in enumerate(N):
        j=i%2;receiver=q*t+j
        M[j].append(grad(F,y[receiver],z[receiver],x0,p))
    for j in range(2):assert rank(np.concatenate(M[j],axis=1),p)==d*len(M[j]),(a,m,p,j)
    print('grouped square',a,m,'r',r,'prime',p,'rank',d*q,flush=True)

if __name__=='__main__':
    for t,d,a,b,n in [(4,2,5,6,1),(4,4,5,6,1),(4,6,5,6,1),(6,2,7,8,1),(6,8,7,8,1),(8,2,11,10,2),(8,10,9,10,1)]:
        for p in (1009,1013):pole_case(t,d,a,b,n,p)
    for a,m in [(7,18),(11,48)]:
        for p in (1009,1013):grouped_square(a,m,p)
    tested=0
    # Solve the d=2,k=2 arithmetic equation before testing the ceiling.
    for a in range(15,501,2):
        for t in range(4,a,2):
            v=t*(a-2)//2+3
            if v%(a-t):continue
            m=v//(a-t)
            if m<a or m%2:continue
            D=a+2*m-2;r=(a*m*m+D-1)//D;p=m//2;tt,k=divmod(r,p);d=2*a*m-tt*(a+m-2)-2*r
            if tt==t and d==2 and k==2:
                n=1+(a-t-1)//2+(m-t-2)//2
                assert n*k>=p
                tested+=1
    print('square arithmetic',tested,flush=True)
    count=0
    for a in range(7,1000,4):
        for j in range(1,(a-5)//2+1):
            t=a-1;d=2*j;k=j+1;m=(a-1)*(a-2)//2+2*j+1;p=m//2;D=a+2*m-2;r=p*t+k
            assert m%2==0 and m>=a and 1<=k<p
            assert (r-1)*D<a*m*m<=r*D
            assert 2*a*m-t*(a+m-2)-2*r==d
            n=1+(a-t-1)//d+(m-t-2)//d
            assert d<=t+2 and k*n>=p
            count+=1
    print('unbounded-family arithmetic',count,flush=True)
