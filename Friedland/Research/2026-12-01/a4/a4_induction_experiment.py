import numpy as np
from math import ceil
P=101

def mat(a,m,x,y,z):
    r=len(x)
    M=np.zeros((a*m*m,r*(a+2*m)),dtype=np.int64)
    for t in range(r):
        off=t*(a+2*m)
        for i in range(a):
            M[i*m*m:(i+1)*m*m,off+i]=np.outer(y[t],z[t]).ravel()%P
        for j in range(m):
            for i in range(a):
                M[i*m*m+j*m:i*m*m+j*m+m,off+a+j]=(x[t,i]*z[t])%P
        for k in range(m):
            for i in range(a):
                M[i*m*m+k:i*m*m+m*m:m,off+a+m+k]=(x[t,i]*y[t])%P
    return M

def rref(A,p=P, want_kernel=False):
    A=A.copy()%p
    n,m=A.shape
    i=0;pivs=[]
    for j in range(m):
        if i>=n:break
        hits=np.flatnonzero(A[i:,j]);
        if len(hits)==0:continue
        k=i+int(hits[0]);A[[i,k]]=A[[k,i]]
        A[i,j:]=A[i,j:]*pow(int(A[i,j]),-1,p)%p
        factors=A[:,j].copy();factors[i]=0
        A[:,j:]=(A[:,j:]-factors[:,None]*A[i,j:])%p
        pivs.append(j);i+=1
    if not want_kernel:return i
    free=next(j for j in range(m) if j not in pivs)
    v=np.zeros(m,dtype=np.int64);v[free]=1
    for k,pivot in enumerate(pivs):v[pivot]=-A[k,free]%p
    return i,v

def q_property(x,y,z,p=P):
    r,a=x.shape;m=y.shape[1]; assert a==4
    PZ=np.column_stack([np.outer(x[t,2:4],z[t]).ravel() for t in range(r)])
    PY=np.column_stack([np.outer(x[t,2:4],y[t]).ravel() for t in range(r)])
    rz,nz=rref(PZ.T,p,True)
    ry,ny=rref(PY.T,p,True)
    if rz!=r or ry!=r: return None
    if rref(nz.reshape(2,m),p)!=2 or rref(ny.reshape(2,m),p)!=2:return None
    return nz.reshape(2,m),ny.reshape(2,m)

def extend(x,y,z,p=P):
    m=y.shape[1];r=len(x)
    prop=q_property(x,y,z,p)
    if prop is None:return None
    nz,ny=prop
    choices=[(j,k) for j in range(m) for k in range(m) if (nz[0,j]*ny[1,k]-nz[1,j]*ny[0,k])%p]
    if not choices:return None
    j,k=choices[0]
    X=np.vstack([x,np.array([[1,0,0,0],[0,1,0,0]],dtype=np.int64)])
    Y=np.zeros((r+2,m+1),dtype=np.int64);Z=Y.copy()
    Y[:r,:m]=y;Z[:r,:m]=z
    Y[r,m]=1;Z[r,m]=1
    Y[r+1,m]=1;Z[r+1,m]=1
    Y[r+1,k]=1;Z[r+1,j]=1
    return X,Y,Z,(j,k)

if __name__=='__main__':
    a,m=4,3;r=2*m-1
    for seed in range(100):
        rng=np.random.default_rng(seed)
        x=rng.integers(0,5,size=(r,a),dtype=np.int64)
        y=rng.integers(0,5,size=(r,m),dtype=np.int64)
        z=rng.integers(0,5,size=(r,m),dtype=np.int64)
        if rref(mat(a,m,x,y,z))!=a*m*m:continue
        ex=extend(x,y,z)
        if ex is None:continue
        X,Y,Z,jk=ex
        rank=rref(mat(a,m+1,X,Y,Z))
        if rank==a*(m+1)**2:
            print('BASE_SEED',seed,'base_rank',a*m*m, 'extend_rank',rank,'j,k',jk)
            print('X',x.tolist());print('Y',y.tolist());print('Z',z.tolist())
            for n in range(m+1,8):
                print('width',n,'rank',rref(mat(a,n,X,Y,Z)),'full',rref(mat(a,n,X,Y,Z))==a*n*n)
                if n<7:
                    ex=extend(X,Y,Z)
                    if ex is None:
                        print('Next genericity failed (expected for specialized point; perturb needed)')
                        break
                    X,Y,Z,jk=ex
            break
    else:print('NO_WITNESS_FOUND')
