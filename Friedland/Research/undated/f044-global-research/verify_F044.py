#!/usr/bin/env python3
"""Exact modular audit of the q=1 grid-line perturbation proof (F044)."""
import numpy as np
from itertools import product

def rref(A,p):
    A=np.array(A,dtype=np.int64,copy=True)%p; n,m=A.shape; i=0; piv=[]
    for j in range(m):
        if i==n: break
        k=np.flatnonzero(A[i:,j])
        if not len(k): continue
        A[[i,i+k[0]]]=A[[i+k[0],i]]
        A[i,j:]=A[i,j:]*pow(int(A[i,j]),-1,p)%p
        u=A[:,j].copy();u[i]=0;active=np.flatnonzero(u)
        A[active,j:]=(A[active,j:]-u[active,None]*A[i,j:])%p
        piv.append(j);i+=1
    return A,piv

def rank(A,p):return len(rref(A,p)[1])
def null(A,p):
    R,piv=rref(A,p);free=[j for j in range(A.shape[1]) if j not in piv]
    K=np.zeros((A.shape[1],len(free)),dtype=np.int64);K[free,np.arange(len(free))]=1
    if piv:K[piv,:]=-R[:len(piv),free]%p
    assert not np.any(A@K%p)
    return K

def solve(A,b,p):
    n=A.shape[1];R,piv=rref(np.column_stack((A,b)),p)
    assert piv==list(range(n)),(A.shape,piv)
    x=R[:n,-1];assert np.array_equal(A@x%p,b%p);return x

def factors(alpha,beta):
    A,B=alpha.shape;S=list(product(range(A),range(B)))
    X=np.eye(A+1,dtype=np.int64)[[i+1 for i,j in S]];Y=np.eye(B+1,dtype=np.int64)[[j+1 for i,j in S]]
    X[:,0]=alpha.flatten();Y[:,0]=beta.flatten();return X,Y,S

def constraints(X,Y,s,p):
    r,a=X.shape;b=Y.shape[1]
    P=(X[:,:,None]*Y[:,None,:]).reshape(r,a*b)%p
    xx=np.kron(X[s],np.eye(b,dtype=np.int64)); yy=np.kron(np.eye(a,dtype=np.int64),Y[s]);e=np.eye(1,a*b,dtype=np.int64)
    return np.vstack((P,xx,yy,e))%p

def grid_lines(alpha,beta,p):
    A,B=alpha.shape; X,Y,S=factors(alpha,beta); border=[0]+[i*(B+1) for i in range(1,A+1)]+list(range(1,B+1));cols=[];Hs=[]
    for s,(i,j) in enumerate(S):
        H=np.zeros((A+1,B+1),np.int64);H[0,0]=1;H[1:,0]=-alpha[:,j];H[0,1:]=-beta[i,:]
        H[1:,1:]=alpha*beta[i,:][None,:]+beta*alpha[:,j][:,None]-alpha*beta;H%=p
        C=constraints(X,Y,s,p);rhs=np.zeros(C.shape[0],np.int64);rhs[-1]=1
        assert np.array_equal(C@H.ravel()%p,rhs)
        assert rank(C,p)==(A+1)*(B+1)
        cols.append(H.ravel()[border]);Hs.append(H.ravel())
    return X,Y,S,np.array(border),np.array(cols).T,np.array(Hs).T

def row_direction(alpha,beta,i,u,p):
    A,B=alpha.shape;D=np.zeros((A*B,A+1),np.int64)
    for j in range(B):D[i*B+j,u+1]=alpha[u,j]
    return D%p

def cycle_formula(alpha,beta,i,u,gamma,p):
    B=alpha.shape[1];S=np.zeros((B,B),np.int64)
    for k in range(B):
        for j in range(B):
            if k!=j:S[k,j]=(int(alpha[u,j]-alpha[u,k])**2*pow(int(alpha[i,j]-alpha[i,k])%p,-1,p))%p
    return (beta[i]-beta[u])*(S@gamma)%p

def derivative(X,Y,DX,DY,Hs,border,p):
    N=[]
    for s in range(X.shape[0]):
        C=constraints(X,Y,s,p)
        D=(constraints((X+DX)%p,(Y+DY)%p,s,p)-constraints((X-DX)%p,(Y-DY)%p,s,p))*pow(2,-1,p)%p
        Hdot=solve(C,-D@Hs[:,s]%p,p);N.append(Hdot[border])
    return np.array(N).T

def gen_grid(A,B,p,seed):
    rng=np.random.default_rng(seed)
    for _ in range(500):
        alpha=rng.integers(0,p,(A,B),dtype=np.int64);beta=rng.integers(0,p,(A,B),dtype=np.int64)
        if all(len(set(a))==B for a in alpha) and all(len(set(b))==A for b in beta.T):yield alpha,beta

def test(A,B,p,seed):
    d=A+B+1;r=A*B;base_expected=1+min(A,B-1)+min(B,A-1)
    for attempt,(alpha,beta) in enumerate(gen_grid(A,B,p,seed),1):
        X,Y,S,border,N,Hs=grid_lines(alpha,beta,p)
        if rank(N,p)!=base_expected:continue
        DX=row_direction(alpha,beta,0,1,p);DY=np.zeros_like(Y)
        if A==B:
            tmp=row_direction(beta.T,alpha.T,0,1,p).reshape(B,A,B+1)
            DY=tmp.transpose(1,0,2).reshape(r,B+1)
        dN=derivative(X,Y,DX,DY,Hs,border,p)
        dxN=dN if A!=B else derivative(X,Y,DX,np.zeros_like(Y),Hs,border,p)
        for j in range(1,B):
            gamma=np.zeros(B,np.int64);gamma[j]=1;gamma[0]=-1
            v=np.zeros(r,np.int64);v[:B]=gamma;v[B:2*B]=-gamma
            assert not np.any(N@v%p)
            formula=cycle_formula(alpha,beta,0,1,gamma,p);calc=dxN@v%p
            assert not np.any(calc[:A+1]) and np.array_equal(calc[A+1:],formula),(A,B,j,calc,formula)
        K=null(N,p);L=null(N.T,p);lift=rank(L.T@dN@K%p,p)
        if base_expected+lift!=d:continue
        for eps in (1,2,3,4,5,6,7,8,9,10):
            XX=(X+eps*DX)%p;YY=(Y+eps*DY)%p;E=[];ok=True
            for s in range(r):
                C=constraints(XX,YY,s,p)[:-1];K1=null(C,p)
                if K1.shape[1]!=1:ok=False;break
                E.append(K1[:,0])
            if not ok:continue
            E=np.array(E).T
            if rank(E,p)!=d:continue
            h=(r+d-1)//d;G=np.zeros((h,r),np.int64);remaining=list(range(r))
            for k in range(h):
                _,idx=rref(E[:,remaining],p);chosen=[remaining[j] for j in idx];G[k,chosen]=1;remaining=[j for j in remaining if j not in set(chosen)]
                if not remaining:break
            gale=np.vstack([E*G[k][None,:] for k in range(h)]);gr=rank(gale,p)
            print(f'LINE_SPAN {A+1}x{B+1} p={p} base={base_expected} derivative={lift} final={d}/{d} eps={eps} attempt={attempt} cycles_checked={B-1} greedy_partition_rank={gr}/{r}',flush=True);return
    raise AssertionError(('no successful specialization',A,B,p))

def jac(X,Y,Z,p):
    r,a=X.shape;b=Y.shape[1];c=Z.shape[1];d=a+b+c;J=np.zeros((a,b,c,r*d),np.int64)
    for t,(x,y,z) in enumerate(zip(X,Y,Z)):
        o=t*d
        for i in range(a):J[i,:,:,o+i]=y[:,None]*z[None,:]%p
        for j in range(b):J[:,j,:,o+a+j]=x[:,None]*z[None,:]%p
        for k in range(c):J[:,:,k,o+a+b+k]=x[:,None]*y[None,:]%p
    return J.reshape(a*b*c,r*d)

def global_test(a,b,p,seed):
    r=(a-1)*(b-1);d=a+b-1;h=(r+d-1)//d;c=r-h;rng=np.random.default_rng(seed)
    for attempt in range(1,20):
        X=rng.integers(0,p,(r,a),dtype=np.int64);Y=rng.integers(0,p,(r,b),dtype=np.int64);Z=rng.integers(0,p,(r,c),dtype=np.int64)
        R=rank(jac(X,Y,Z,p),p)
        if R==a*b*c:
            print(f'ORIGINAL_FULL {a}x{b}x{c} r={r} p={p} rank={R}/{a*b*c} attempt={attempt}',flush=True);return
    raise AssertionError((a,b,p))

if __name__=='__main__':
    cases=((3,3),(3,4),(3,5),(3,7),(4,4),(4,6),(5,5),(5,7),(6,6))
    for p in (1009,1013):
        for i,(A,B) in enumerate(cases):test(A,B,p,44000+i)
        for i,(a,b) in enumerate(((4,4),(4,5),(5,5),(5,6))):global_test(a,b,p,44100+i)
    print('ALL_18_LINE_SPAN_AND_8_ORIGINAL_FULL_TESTS_PASSED')
