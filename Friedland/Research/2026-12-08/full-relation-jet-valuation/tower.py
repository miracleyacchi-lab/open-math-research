from verify import *

def tower(B,D,p):
    # polynomial degree <=1 throughout: multiply by constant Q, divide columns in kernel by t
    # after division some columns become constant, the degree remains <=1
    n=B.shape[1]; move=int(np.count_nonzero(np.any(D,axis=1))); bound=min(n,move)
    A=B.copy();E=D.copy();orders=[];scale=1;ranks=[]
    while True:
        piv=rref(A,p)[1];rho=len(piv);ranks.append(rho)
        if rho==n:return ranks,orders,scale,A,E
        delta=n-rho
        if sum(orders)+delta>bound:return ranks,orders,scale,None,None
        K=null(A,p);Q=np.column_stack([np.eye(n,dtype=np.int64)[:,piv],K]);assert rank(Q,p)==n
        scale=scale*det(Q,p)%p;orders.append(delta)
        assert not np.any(A@K%p)
        A,E=np.column_stack([A[:,piv],E@K%p]),np.column_stack([E[:,piv],np.zeros((len(A),delta),dtype=np.int64)])

def interpolate(values,p):
    # Newton forward differences, convert to monomial coefficients
    n=len(values)-1; f=np.array(values,dtype=np.int64)%p; basis=np.array([1],dtype=np.int64); out=np.zeros(n+1,dtype=np.int64)
    for j in range(n+1):
        out[:len(basis)]=(out[:len(basis)]+f[0]*basis)%p
        if j<n:
            f=(f[1:]-f[:-1])%p
            basis=np.convolve(basis,np.array([-j,1],dtype=np.int64))%p*pow(j+1,-1,p)%p
    return out

def witness(p):
    a,b,c=5,6,6;r=12;L=10
    # Fix integer data, not a fresh random configuration at each prime.
    rng=np.random.default_rng(61208);Y=rng.integers(0,1009,(r,b));Z=rng.integers(0,1009,(r,c))
    centers=[0,3,0,3,4,3,3,4,2,1,3,2]; targets=[4,2,3,0,2,1,3,3,3,0,2,1];slopes=[984,336,698,376,522,450,0,427,866,403,137,296]
    X=np.eye(a,dtype=np.int64)[centers];U=np.eye(a,dtype=np.int64)[targets]*np.array(slopes)[:,None]
    N=null((Y[:,:,None]*Z[:,None,:]).reshape(r,b*c)%p,p);H=N.shape[1];assert H==24;NN=N.reshape(b,c,H);W=[]
    for i in range(r):
        # Fixed coordinate complements: omit first coordinate, whose factor is nonzero.
        assert Y[i,0]%p and Z[i,0]%p
        w=[]
        for side,F,other in [(0,Y,Z),(1,Z,Y)]:
            for v in np.eye(F.shape[1],dtype=np.int64)[1:]:
                w.append((np.einsum('i,j,ijh->h',v,other[i],NN) if side==0 else np.einsum('i,j,ijh->h',other[i],v,NN))%p)
        W.append(w)
    W=np.array(W);S=[rank(W[np.array(centers)==j].reshape(-1,H),p) for j in range(a)];assert S==[18,10,18,24,18]
    cross=np.stack([Y[5]@np.einsum('j,ijh->ih',Z[9],NN),Y[9]@np.einsum('j,ijh->ih',Z[5],NN)])%p
    assert rank(cross,p)==2 and rank(np.vstack([W[5],cross]),p)==L and rank(np.vstack([W[9],cross]),p)==L
    def mat(X):return (X[:,None,:,None]*W[:,:,None,:]).reshape(r*L,a*H)%p
    B,D=mat(X),mat(U);ranks,orders,scale,A,E=tower(B,D,p);print(p,ranks,orders,flush=True);assert ranks==[88,112,118,120] and orders==[32,8,2]
    vals=[det((B+t*D)%p,p) for t in range(121)];coeff=interpolate(vals,p);idx=np.flatnonzero(coeff);assert idx[0]==sum(orders)==42
    assert coeff[42]*scale%p==det(A,p)
    for t in [121,127,301]:assert sum(int(v)*pow(t,j,p) for j,v in enumerate(coeff))%p==det((B+t*D)%p,p)
    print(f'p={p} fixed 5x6x6 centers={centers} local_span={S} ranks={ranks} extracted={orders} det_valuation={idx[0]} coefficient={coeff[42]} degree={idx[-1]} independent_interpolation=PASS',flush=True)

if __name__=='__main__':
    for p in (1009,1013):witness(p)
    for p in (1009,1013):
        for a,b,c,cs in [(5,6,6,[4]),(5,6,6,[5,5]),(5,6,6,[6]),(3,5,5,[2]),(7,8,8,[6,6])]:
            B,D,*_=matrices(a,b,c,cs,p,20261208);ranks,orders,scale,A,E=tower(B,D,p);print(f'p={p} format={a,b,c} clusters={cs} ranks={ranks} extracted={orders} full={A is not None}',flush=True)
