import itertools as it
import numpy as np

def rref(M,p):
    A=np.asarray(M,dtype=np.int64).copy()%p
    r=0; piv=[]
    for j in range(A.shape[1]):
        ix=np.flatnonzero(A[r:,j]);
        if not len(ix): continue
        k=r+int(ix[0]); A[[r,k]]=A[[k,r]]
        A[r,j:]=A[r,j:]*pow(int(A[r,j]),-1,p)%p
        inds=np.flatnonzero(A[:,j]); inds=inds[inds!=r]
        for block in np.array_split(inds,max(1,(len(inds)+127)//128)):
            A[block,j:]=(A[block,j:]-A[block,j,None]*A[r,None,j:])%p
        piv.append(j); r+=1
        if r==len(A):break
    return A,piv

def null(M,p):
    A,J=rref(M,p); K=[i for i in range(A.shape[1]) if i not in set(J)]
    N=np.zeros((A.shape[1],len(K)),dtype=np.int64)
    N[K,range(len(K))]=1
    N[J,:]=-A[:len(J),K]%p
    assert not np.any((M@N)%p)
    return N

def rank(M,p):return len(rref(M,p)[1])

def coeff(pencils,ds,p):
    # affine chart of multihomogeneous binary forms: degrees 0..d_i
    G=len(ds); shape=tuple(d+1 for d in ds); H=pencils[0][0].shape[0]
    mon=list(it.product(*(range(x) for x in shape))); index={a:i for i,a in enumerate(mon)}
    sizes=[x[0].shape[1] for x in pencils]; cols=sum(n*d*len(mon)//(d+1) for n,d in zip(sizes,ds))
    T=np.zeros((H*len(mon),cols),dtype=np.int64); c=0
    for g,((P0,P1),d,n) in enumerate(zip(pencils,ds,sizes)):
        for a in mon:
            if a[g]==d:continue
            b=list(a);b[g]+=1; b=tuple(b)
            for i,M in [(index[a],P0),(index[b],P1)]:T[i*H:(i+1)*H,c:c+n]=M
            c+=n
    assert c==cols
    return T%p

def shift(d):
    P0=np.zeros((d,d+1),dtype=np.int64);P1=P0.copy()
    for i in range(d):P0[i,i+1]=1;P1[i,i]=-1
    return P0,P1

def abstract(p):
    count=0
    for ds in [(1,1),(2,2),(2,3),(1,2,2),(2,2,2),(1,3,4)]:
        H=sum(ds); pencils=[];off=0
        for d in ds:
            M=[]
            for z in shift(d):
                A=np.zeros((H,d+1),dtype=np.int64);A[off:off+d]=z;M.append(A)
            off+=d;pencils.append(M)
        T=coeff(pencils,ds,p); assert T.shape[0]==T.shape[1];assert rank(T,p)==T.shape[1]
        # making one pencil shorter leaves a polynomial kernel below quota
        d=ds[0]; bad=[x.copy() for x in pencils[0]];bad[0][0,1]=0;bad[1][0,0]=0
        U=coeff([bad]+pencils[1:],ds,p);assert rank(U,p)<U.shape[1]
        print('abstract',p,ds,'full',T.shape,'negative pass',flush=True);count+=2
    return count

def actual(p,a,m,gs,seed,allow_jump=False):
    rng=np.random.default_rng(seed);r=(a*m*m+a+2*m-3)//(a+2*m-2);ts=[d*r//a for d in gs];assert sum(ts)==r-1
    Y=rng.integers(0,p,(r,m),dtype=np.int64);Z=rng.integers(0,p,(r,m),dtype=np.int64)
    V=(Y[:,:,None]*Z[:,None,:]).reshape(r,m*m)%p; N=null(V,p); H=N.shape[1];assert H==m*m-r
    NN=N.reshape(m,m,H); yy=np.einsum('ij,jkh->ikh',Y,NN)%p; zz=np.einsum('ij,kjh->ikh',Z,NN)%p
    # use both full m-coordinate arms; one redundant direction per arm
    dims=[];pencils=[];quotas=[];off=0
    for d,t in zip(gs,ts):
        X=rng.integers(0,p,(t,d),dtype=np.int64)
        W=[]
        for j in range(t):
            h=off+j
            W.extend([(x[:,None,None]*v[None,:,:]).transpose(1,0,2).reshape(m,d*H) for x,v in [(X[j],zz[h]),(X[j],yy[h])]])
        C=np.vstack(W)%p; K=null(C,p);n=K.shape[1];dims.append(n)
        expected=max(0,d*H-t*(2*m-2));assert n>=expected and (allow_jump or n==expected),(a,m,p,d,t,n,expected)
        if expected:quotas.append(expected)
        if expected:
            A=K.reshape(d,H,n)
            # raw mixed target has two radial redundancies (both vanish on N)
            base=np.concatenate([zz[-1],yy[-1]],axis=0)
            xx=rng.integers(0,p,(2,d),dtype=np.int64)
            P=[base@np.einsum('i,ihn->hn',x,A)%p for x in xx];pencils.append(P)
        off+=t
    ds=quotas;J=np.concatenate([P[0]+P[1] for P in pencils],axis=1)%p
    assert rank(J,p)==J.shape[1]
    # If a single evaluation is injective on the entire special sum, its
    # polynomial extension is injective over the rational function field.
    # For modest tests additionally build the literal coefficient matrix.
    shape=(2*m*np.prod([n+1 for n in ds]),sum(n*n*np.prod([x+1 for x in ds])//(n+1) for n in ds))
    if shape[0]*shape[1]<=1000000 and not allow_jump:
        T=coeff(pencils,ds,p); assert rank(T,p)==T.shape[1];literal='literal '+str(T.shape)
    else:literal='coefficient injectivity follows from full evaluation; dense expansion skipped'
    print('actual',p,(a,m,m),r,'dims',dims,'quotas',ds,'joint',J.shape[1],literal,flush=True)


def coordinate_jump(p):
    # One actual shared mixed pair and six shared pure pairs.
    m=3; pairs=[(1,2),(2,0),(0,2),(2,1),(1,1),(2,2),(0,0)]
    Y=np.eye(m,dtype=np.int64)[[i for i,j in pairs]];Z=np.eye(m,dtype=np.int64)[[j for i,j in pairs]]
    V=(Y[:,:,None]*Z[:,None,:]).reshape(7,9); N=null(V,p); H=N.shape[1]; assert H==2
    NN=N.reshape(m,m,H);yy=np.einsum('ij,jkh->ikh',Y,NN)%p;zz=np.einsum('ij,kjh->ikh',Z,NN)%p
    pencils=[];base=np.concatenate([zz[-1],yy[-1]],axis=0)
    for g in range(2):
        X=np.eye(2,dtype=np.int64);C=[]
        for j in range(2):
            h=2*g+j
            C.extend([(X[j,:,None,None]*v[None,:,:]).transpose(1,0,2).reshape(m,2*H) for v in [zz[h],yy[h]]])
        K=null(np.vstack(C)%p,p);assert K.shape[1]==2
        A=K.reshape(2,H,2);pencils.append([base@A[i]%p for i in range(2)])
    # All possible outputs in a two-dimensional common subspace;
    # whole special source dimension is 4. Quotas (1,1) are chosen.
    assert rank(np.concatenate([z for P in pencils for z in P],axis=1),p)==2
    T=coeff(pencils,[1,1],p);assert rank(T,p)==T.shape[1]==8
    print('actual coordinate two jumps',p,'source 2+2, quotas 1+1, output support 2, coefficient rank 8/8',flush=True)

if __name__=='__main__':
    for p in [1009,1013]:
        abstract(p)
        coordinate_jump(p)
        actual(p,9,14,[4,3,2],20261208+p)
        actual(p,15,18,[4,3,3,3,2],20261209+p)
    actual(101,9,14,[4,3,2],20261309,allow_jump=True)
