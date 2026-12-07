"""Exact prime-field verification of the generalized-head core reduction.
Uses actual invertible head matrices, actual tails, and the unscaled pure
strip equations. No random independent tangent coefficients.
"""
import numpy as np
import sys
from arithmetic import cd, interval, r


def rr(A,p, stop=None):
    A=np.array(A,dtype=np.int64,copy=True)%p
    h,w=A.shape; row=0; piv=[]
    for j in range(w if stop is None else stop):
        if row==h: break
        nz=np.flatnonzero(A[row:,j])
        if not len(nz):continue
        k=row+int(nz[0]); A[[row,k]]=A[[k,row]]
        A[row]=(A[row]*pow(int(A[row,j]),-1,p))%p
        z=A[:,j].copy();z[row]=0
        A=(A-z[:,None]*A[row])%p
        piv.append(j);row+=1
    return A,piv


def rank(A,p):return len(rr(A,p)[1])
def inv(A,p):
    n=len(A); Z,ps=rr(np.concatenate([A,np.eye(n,dtype=np.int64)],axis=1),p,n)
    return Z[:,n:] if len(ps)==n else None

def randmat(rng,n,p):
    while True:
        X=rng.integers(p,size=(n,n),dtype=np.int64); Y=inv(X,p)
        if Y is not None:return X,Y

def core(d,K,L,p,keep):
    s=d+1;n=len(keep);idx={v:i for i,v in enumerate(keep)}
    J=np.zeros((2*K*(d-1),2*s*n),dtype=np.int64);row=0
    for l in range(K):
        for side in range(2):
            for t in range(d):
                if t==l:continue
                z=t*d+l if side==0 else l*d+t
                for i in range(s):
                    J[row,2*i*n+idx[z]]=1
                    J[row,(2*i+1)*n+idx[z]]=L[i,l]
                row+=1
    return J%p


def block(d,K,B,p,rng,used,L,keep):
    s=d+1;n=len(keep);E=np.eye(d,dtype=np.int64)[:,:K]
    used0=[set(v) for v in used]
    for attempt in range(30):
        heads=[randmat(rng,B,p) for _ in range(2*s)]
        P=np.stack([v[0] for v in heads[:s]]);Pi=np.stack([v[1] for v in heads[:s]])
        Z=np.stack([v[0] for v in heads[s:]]);Zi=np.stack([v[1] for v in heads[s:]])
        U=rng.integers(p,size=(s,B,d),dtype=np.int64);V=rng.integers(p,size=(s,B,d),dtype=np.int64)
        tau=[]; cur=[set(v) for v in used0]
        for i in range(s):
            vals=np.array([x for x in range(p) if x not in cur[i]],dtype=np.int64)
            x=rng.choice(vals,B,replace=False);cur[i].update(x.tolist());tau.append(x)
        tau=np.array(tau)
        J=np.zeros((2*K*B,2*s*n),dtype=np.int64);good=True
        for i in range(s):
            # coordinates of other heads in pair i's head bases
            eq=np.zeros((2*d*B,2*d*B),dtype=np.int64)
            rhs=np.zeros((2*d*B,2*n),dtype=np.int64);row=0
            for j in range(s):
                if j==i:continue
                alpha=(Pi[i]@P[j])%p;beta=(Zi[i]@Z[j])%p
                for t in range(B):
                    a=alpha[:,t];b=beta[:,t]
                    u=(U[j,t]-a@U[i])%p; v=(V[j,t]-b@V[i])%p
                    e=np.outer(u,v).reshape(-1)[keep]%p
                    # F0 and F1 components; w_t=(-tau_t,1).
                    eq[row,:d*B]=((-a*tau[i])[:,None]*v).reshape(-1)%p
                    eq[row,d*B:]=((-b*tau[i])[:,None]*u).reshape(-1)%p
                    eq[row+1,:d*B]=(a[:,None]*v).reshape(-1)%p
                    eq[row+1,d*B:]=(b[:,None]*u).reshape(-1)%p
                    rhs[row,:n]=-e;rhs[row+1,n:]=-e;row+=2
            assert row==2*d*B
            ei=inv(eq,p)
            if ei is None:good=False;break
            maps=(ei@rhs)%p
            # check actual simultaneous solution, not just inverse computation
            assert not np.any((eq@maps-rhs)%p)
            phi=maps[:d*B].reshape(B,d,2*n);psi=maps[d*B:].reshape(B,d,2*n)
            A=J[:,2*i*n:2*(i+1)*n]
            for l in range(K):
                for t in range(B):
                    a=Pi[i,:,t];b=Zi[i,:,t]
                    # standard head row/column, subtract core-tail contribution
                    rowv=np.einsum('t,tn->n',(a*(L[i,l]-tau[i]))%p,phi[:,l,:])%p
                    colv=np.einsum('t,tn->n',(b*(L[i,l]-tau[i]))%p,psi[:,l,:])%p
                    er=np.outer(a@U[i]%p,E[:,l]).reshape(-1)[keep]%p
                    ec=np.outer(E[:,l],b@V[i]%p).reshape(-1)[keep]%p
                    rowv[:n]-=er;rowv[n:]-=L[i,l]*er
                    colv[:n]-=ec;colv[n:]-=L[i,l]*ec
                    A[l*B+t]=rowv%p;A[(K+l)*B+t]=colv%p
        if good:
            for i in range(s):used[i].update(cur[i])
            return J,attempt
    raise RuntimeError(('pure strip singular',d,K,B,p))


def boundary_plan(d,K):
    s=d+1;n=2*s;Q=d*d-K;N=s*d*d;m=cd(N,K)-d
    b,R=divmod(Q,2*K);q=m-d-n*b
    if q<=0:return m,[b-1]*(-q)+[b]*(n+q)
    assert 2<=q<=b
    return m,[b]*n+[q]


def high_plan(d):
    s=d+1;n=2*s;k=d//2;K=k+1
    if d%2==0:m=2*d*d+d-4;bs=[d-2]*2+[d-1]*(n-2)
    else:m=2*d*d+d-2;bs=[d-1]*n
    return K,m,bs


def verify(d,K,m,bs,p):
    s=d+1;keep=np.array([i*d+j for i in range(d) for j in range(d) if not (i==j and i<K)],dtype=np.int64)
    rng=np.random.default_rng(34567+d*100+K+p)
    assert sum(bs)==m-d and min(bs)>=2
    assert r(2*s,m)==s*(m-d)+K
    for trial in range(5):
        L=np.stack([rng.choice(np.arange(2,p),K,replace=False) for _ in range(s)])
        out=[core(d,K,L,p,keep)];used=[set() for _ in range(s)];retry=0
        for B in bs:
            J,z=block(d,K,B,p,rng,used,L,keep);out.append(J);retry+=z
        A=np.concatenate(out);rk=rank(A,p);need=2*s*len(keep)
        print('ACTUAL_GENERAL_HEADS',p,'a,m,K',2*s,m,K,'blocks',bs,'shape',A.shape,'rank',rk,'retry',retry,'trial',trial,flush=True)
        if rk==need:return
    raise AssertionError('full rank not found')

if __name__=='__main__':
    cases=[(4,2),(5,2),(6,3),(7,3),(4,3),(5,3),(6,4),(7,4)]
    if len(sys.argv)>1:cases=[tuple(map(int,t.split(','))) for t in sys.argv[1:]]
    for p in (1009,1013):
        for d,K in cases:
            if K<=d//2:m,bs=boundary_plan(d,K)
            else:kk,m,bs=high_plan(d);assert kk==K
            verify(d,K,m,bs,p)
    print('ALL_GENERAL_HEAD_CHECKS_PASS',flush=True)
