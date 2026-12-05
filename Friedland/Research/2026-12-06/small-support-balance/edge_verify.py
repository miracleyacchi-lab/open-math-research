import numpy as np
from verify import rref, basis, rank, null, outer
from itertools import combinations

def check(a,b,c,r,p,mode):
    rng=np.random.default_rng(61206+100*a+10*b+c)
    X=rng.integers(1,p,size=(a,r));Y=rng.integers(1,p,size=(b,r))
    if mode=='curve':
        t=rng.choice(np.arange(1,p),r,replace=False)
        Z=np.array([[pow(int(v),l,p) for l in range(c)] for v in t])
    else:
        Z=np.column_stack((np.ones(r,dtype=np.int64),rng.integers(1,p,size=(r,c-1))))
    assert rank(X,p)==a and rank(Y,p)==b
    E,ep=rref(np.array([outer(X[:,i],Y[:,i]) for i in range(r)]),p)
    assert len(E)==r
    K=a*b-r; free=[j for j in range(a*b) if j not in ep]
    def quot(v):
        v=np.atleast_2d(v)
        return ((v-v[:,ep]@E)%p)[:,free]
    J=[]
    for i in range(r):
        x=X[:,i];y=Y[:,i];z=Z[i]
        J.extend(np.einsum('i,j,k->ijk',v,y,z).ravel() for v in np.eye(a,dtype=int))
        J.extend(np.einsum('i,j,k->ijk',x,v,z).ravel() for v in np.eye(b,dtype=int))
        J.extend(np.einsum('i,j,k->ijk',x,y,v).ravel() for v in np.eye(c,dtype=int))
    J=np.array(J)%p; jr=rank(J,p); delta=a*b*c-jr
    # Literal ordered pair difference rows in the actual quotient.
    M=np.array([outer(quot(outer(X[:,i],Y[:,j]))[0],Z[i,1:]-Z[j,1:]) for i in range(r) for j in range(r)])%p
    mr=rank(M,p)
    assert K*(c-1)-mr==delta
    assert rank(M.T,p)==mr
    # Independent construction of the map from actual cross relations to the remaining arms.
    P=[]
    for i in range(r):
        for j in range(r):
            blocks=np.zeros((r,K),dtype=np.int64)
            q=quot(outer(X[:,i],Y[:,j]))[0]
            blocks[j]=(blocks[j]+q)%p;blocks[i]=(blocks[i]-q)%p
            P.append(blocks.ravel())
    P=np.array(P); pr=rank(P,p)
    s=a+b-2
    ts=[rank(quot(np.array([outer(v,Y[:,i]) for v in np.eye(a,dtype=int)]+[outer(X[:,i],v) for v in np.eye(b,dtype=int)])),p) for i in range(r)]
    assert pr==sum(ts)-K
    if all(v==s for v in ts):
        assert pr==r*r-r-(r-a)*(r-b)==r*s-K
        NX=null(X,p);NY=null(Y,p)
        gauge=[np.diag(np.eye(r,dtype=np.int64)[i]).ravel() for i in range(r)]
        gauge.extend(outer(v,w) for v in NX for w in NY)
        gauge=np.array(gauge)
        assert rank(gauge,p)==r+(r-a)*(r-b)
        assert not np.any(gauge@P%p) and not np.any(gauge@M%p)
    # Explicit conormal reconstruction from edge kernel for ALL basis vectors.
    # V basis as null(E). Convert quotient-coordinate dual vector to actual matrix via null of E.
    V=null(E,p); assert len(V)==K
    # q coordinates are the dot products with V (V has identity on nonpivots).
    Xpivot=rref(X,p)[1]; Ypivot=rref(Y,p)[1]
    XP=X[:,Xpivot];YP=Y[:,Ypivot]
    def inv(A):
        n=len(A); rr,piv=rref(np.hstack((A,np.eye(n,dtype=np.int64))),p)
        assert piv==list(range(n));return rr[:,n:]
    XL=inv(XP.T); YR=inv(YP)
    count=0
    for v in null(M,p):
        # outer flattened in K x (c-1) order.
        H=(v.reshape(K,c-1).T@V%p).reshape(c-1,a,b)
        Ms=np.array([X.T@h@Y%p for h in H]); M0=-np.sum(Z[:,1:].T[:,:,None]*Ms,axis=0)%p
        assert not np.any((M0+np.sum(Ms*Z[:,1:].T[:,None,:],axis=0))%p)
        H0=XL@M0[np.ix_(Xpivot,Ypivot)]@YR%p
        assert not np.any((X.T@H0@Y-M0)%p)
        Hfull=np.concatenate((H0[None],H),axis=0).transpose(1,2,0).ravel()
        assert not np.any(J@Hfull%p);count+=1
    assert count==delta
    print(a,b,c,r,p,mode,'J',jr,'edge',mr,'delta',delta,'gauge quotient',pr,'reconstructed',count,flush=True)
    return count

if __name__=='__main__':
    n=0; d=0
    # Includes expected critical, deliberately subabundant, and known excluded odd-3 controls.
    forms=[(3,3,3,4),(3,5,5,7),(3,5,5,8),(3,4,7,8),(4,4,5,8),(5,6,6,12),(5,7,8,16),(6,6,6,14),(4,5,6,6),(5,5,7,8)]
    for a,b,c,r in forms:
        for p in (1009,1013):
            for mode in ('random','curve'):
                d+=check(a,b,c,r,p,mode);n+=1
    print('TOTAL',n,'reconstructed conormal basis vectors',d)
