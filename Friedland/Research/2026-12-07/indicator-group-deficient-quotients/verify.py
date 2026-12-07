import numpy as np
from math import gcd,lcm
from scan import indicator_parameters,single_rank,local_rank,grid
from prior import cd

def rref(A,p,full=True):
    A=np.array(A,dtype=np.int64,copy=True)%p;m,n=A.shape;k=0;piv=[]
    for j in range(n):
        if k==m:break
        nz=np.flatnonzero(A[k:,j])
        if not len(nz):continue
        i=k+nz[0];A[[i,k]]=A[[k,i]]
        A[k,j:]=A[k,j:]*pow(int(A[k,j]),-1,p)%p
        start=0 if full else k+1;col=A[start:,j].copy()
        if full:col[k]=0
        A[start:,j:]=(A[start:,j:]-col[:,None]*A[k,j:])%p
        piv.append(j);k+=1
    return A,piv

def null(A,p):
    A=np.asarray(A,dtype=np.int64);R,J=rref(A,p);n=A.shape[1];K=[i for i in range(n) if i not in J]
    X=np.zeros((n,len(K)),dtype=np.int64);X[K,np.arange(len(K))]=1
    X[J,:]=-R[:len(J),K]%p
    assert not np.any(A@X%p)
    return X

def rank(A,p):return len(rref(A,p,False)[1])

def groups(a,b,d,n):
    z,g,H0,s0,m0,n0=indicator_parameters(a,b,d)
    S,D,r,L,e,u,h,B=z;t=d+u;f=t+1
    assert L+1+n*L<=b and (n0 is None or n<=n0)
    mcounts=[(L+1)//s0+int(i<(L+1)%s0) for i in range(s0)]
    sizes=[L-m for m in mcounts]+[L-1]*H0+[L]*(f-s0-H0)
    assert len(sizes)==f and sum(sizes)==b and min(sizes)>0
    gl=[[] for _ in sizes];pos=0
    for j,m in enumerate(mcounts):gl[j].extend(range(pos,pos+m));pos+=m
    assert pos==L+1
    unused=[]
    for k in range(n):
        labels=list(range(L+1+k*L,L+1+(k+1)*L));off=0
        for j,m in enumerate(mcounts):gl[j].extend(labels[off:off+m-1]);off+=m-1
        unused.extend(labels[off:])
    assert len(unused)==n*min(g,L)
    hits=min(len(unused),H0)
    for j,label in enumerate(unused[:hits]):gl[s0+j].append(label)
    extra=iter(unused[hits:]+list(range(L+1+n*L,b)))
    for i,sz in enumerate(sizes):
        assert len(gl[i])<=sz
        while len(gl[i])<sz:gl[i].append(next(extra))
    assert next(extra,None) is None and sorted(sum(gl,[]))==list(range(b))
    return gl,hits

def indicator_graph(a,b,d,n,p,seed):
    z,g,H0,s0,m0,n0=indicator_parameters(a,b,d);S,D,r,L,e,u,h,B=z;t=d+u;f=t+1
    gl,hits=groups(a,b,d,n);assert f+b==D
    owner=np.empty(b,dtype=np.int64)
    for j,grp in enumerate(gl):owner[grp]=j
    rng=np.random.default_rng(seed);v=rng.choice(np.arange(1,p),size=b,replace=False);w=rng.choice(np.arange(1,p),size=f,replace=False)
    T=[]
    for i in range(L+1+n*L):
        A=np.zeros((D,t),dtype=np.int64);col=0
        for j,grp in enumerate(gl):
            if j==owner[i]:continue
            A[j,col]=1
            A[f+np.array(grp),col]=[(int(w[j]-w[owner[i]])*pow(int(v[i]-v[k])%p,-1,p))%p for k in grp]
            col+=1
        assert col==t;T.append(A)
    source=T[:L+1];ext=null(np.concatenate(source,axis=1),p);assert ext.shape[1]==H0
    assert all(rank(ext[i*t:(i+1)*t],p)==H0 for i in range(L+1))
    E=source[0]@ext[:t]%p
    K=[A@null(rng.integers(p,size=(u,t),dtype=np.int64),p)%p for A in T]
    assert all(A.shape[1]==d for A in K)
    W0=[];W1=[]
    for k in range(n):
        i=L+1+k*L
        Z=np.concatenate(T[i:i+L],axis=1);P=np.concatenate(K[i:i+L],axis=1)
        assert rank(Z,p)==L*t and rank(P,p)==L*d
        W0.append(null(Z.T,p).T@E%p);W1.append(null(P.T,p).T@E%p)
    rr0=rank(np.concatenate(W0),p);rr1=rank(np.concatenate(W1),p)
    assert rr0==hits and rr1==min(H0,n*(L*u+min(g,L)))
    return (g,L,n,H0,hits,rr0,rr1)

def generic_graph(a,b,d,F,W,p,seed):
    z,g,H0,s0,m0,n0=indicator_parameters(a,b,d);S,D,r,L,e,u,h,B=z;t=d+u;f=t+1
    assert (L+1)*F+L*W<=b
    rng=np.random.default_rng(seed);v=rng.choice(np.arange(1,p),size=b,replace=False);w=rng.choice(np.arange(1,p),size=b,replace=False)
    # F is a (t+1)-plane in B* containing the all-ones covector.
    Z=np.column_stack([np.ones(b,dtype=np.int64),rng.integers(p,size=(b,t),dtype=np.int64)])
    assert rank(Z,p)==f
    T=[]
    for i in range((L+1)*F+L*W):
        C=null(Z[i:i+1],p);assert C.shape[1]==t
        slopes=np.zeros(b,dtype=np.int64)
        for k in range(b):
            if k!=i:slopes[k]=int(w[k]-w[i])*pow(int(v[i]-v[k])%p,-1,p)%p
        A=np.concatenate([C,(Z@C%p)*slopes[:,None]%p],axis=0);T.append(A)
    K=[A@null(rng.integers(p,size=(u,t),dtype=np.int64),p)%p for A in T]
    assert all(A.shape[1]==d for A in K)
    EE=[];RR=[];lam=[]
    for s in range(F):
        i=(L+1)*s;ext=null(np.concatenate(T[i:i+L+1],axis=1),p);rel=null(np.concatenate(K[i:i+L+1],axis=1),p)
        assert ext.shape[1]==H0 and rel.shape[1]==h
        E=T[i]@ext[:t]%p;R=K[i]@rel[:d]%p
        assert rank(E,p)==H0 and rank(R,p)==h
        EE.append(E);RR.append(R)
    for j in range(W):
        i=(L+1)*F+j*L;Q=null(np.concatenate(K[i:i+L],axis=1).T,p).T;assert Q.shape==(e,D);lam.append(Q)
    for E in EE:
        for n in range(1,W+1):assert rank(np.concatenate([Q@E%p for Q in lam[:n]],axis=0),p)>=single_rank(n,L,u,g,H0,n0)
    coef=rng.integers(p,size=(W,F),dtype=np.int64)
    J=np.concatenate([np.concatenate([int(coef[j,s])*(lam[j]@R%p)%p for s,R in enumerate(RR)],axis=1) for j in range(W)],axis=0)
    rr=rank(J,p);target=local_rank(F,W,h,L,u,g,H0,n0);assert rr>=target
    return rr,target

def actual(a,b,c,d,p,seed):
    z,g,H0,s0,m0,n0=indicator_parameters(a,b,d);S,D,r,L,e,u,h,B=z;k=r-c;F=r-k*L;W=k-F
    Gd=lcm(gcd(r,a),gcd(r,b),gcd(r,c));old=grid(F,W,h,e,L,u,b,B,g,H0,n0,0);new=grid(F,W,h,e,L,u,b,B,g,H0,n0,1)
    assert old>=Gd>new and cd(a*b*c,S+c)==r and W*e>=F*h
    rng=np.random.default_rng(seed);X=rng.integers(p,size=(r,a),dtype=np.int64);Y=rng.integers(p,size=(r,b),dtype=np.int64)
    H=null((X[:,:,None]*Y[:,None,:]).reshape(r,a*b),p);assert H.shape[1]==D
    H3=H.reshape(a,b,D);K=[]
    for i in range(r):
        A=np.concatenate([(H3*Y[i][None,:,None]).sum(axis=1),(H3*X[i][:,None,None]).sum(axis=0)],axis=0)%p
        K.append(null(A,p));assert K[-1].shape[1]==d
    src=[list(range(s*(L+1),(s+1)*(L+1))) for s in range(F)];start=F*(L+1)
    recv=[list(range(start+j*L,start+(j+1)*L)) for j in range(W)];assert start+W*L==r
    U=[];lam=[];G=np.zeros((k,r),dtype=np.int64)
    for s,ids in enumerate(src):
        G[s,ids]=1;R=null(np.concatenate([K[i] for i in ids],axis=1),p);assert R.shape[1]==h
        U.append(K[ids[0]]@R[:d]%p);assert rank(U[-1],p)==h
    for j,ids in enumerate(recv):
        G[F+j,ids]=1;A=null(np.concatenate([K[i] for i in ids],axis=1).T,p).T;assert A.shape==(e,D);lam.append(A)
    alpha=rng.integers(p,size=(W,F),dtype=np.int64)
    for j in range(W):
        for s in range(F):G[F+j,src[s][0]]=alpha[j,s]
    J=np.concatenate([np.concatenate([int(alpha[j,s])*(lam[j]@U[s]%p)%p for s in range(F)],axis=1) for j in range(W)],axis=0)
    rr=rank(J,p);assert rr==F*h and rank(G,p)==k
    literal=None
    if r*d<=1600:
        M=np.concatenate([(G[:,i,None,None]*A[None,:,:]).reshape(k*D,d)%p for i,A in enumerate(K)],axis=1)
        literal=rank(M,p);assert literal==r*d
    return (a,b,c,r),(L,e,u,g,h,F,W),old,new,Gd,rr,literal

def retry(fun,args,p,seed):
    for j in range(12):
        try:return fun(*args,p,seed+j),j+1
        except AssertionError:
            print('RETRY',fun.__name__,p,args,j+1,flush=True)
            if j==11:raise

def main():
    ni=ng=na=nl=0
    # Deliberately include clustered-source cases with g<L and a=4,5;
    # also the g>=L cases for L=2,3,4,5 and g=L exact quotient capacity.
    ipars=[(4,10,7),(5,15,11),(5,42,18),(4,36,10),(4,40,18),(4,37,8),(4,46,10),(4,49,11),(5,81,17)]
    apars=[(5,15,28,11),(5,17,32,12),(6,18,45,13),(4,21,39,8),(4,36,76,10),(4,46,104,10),(5,42,105,18)]
    for p in (1009,1013):
        for i,abc in enumerate(ipars):
            z=indicator_parameters(*abc)
            if z is None:continue
            (_,D,r,L,e,u,h,B),g,H0,s0,m0,n0=z;b=abc[1];lim=(b-L-1)//L
            for n in range(1,min(4,lim,n0 if n0 is not None else lim)+1):
                result,at=retry(indicator_graph,(*abc,n),p,7021+100*i+10*n)
                ni+=1;print('INDICATOR',p,(*abc,n),result,'attempt',at,flush=True)
            for F in range(1,min(2,b//(L+1))+1):
                for W in range(1,min(4,(b-F*(L+1))//L)+1):
                    result,at=retry(generic_graph,(*abc,F,W),p,10621+100*i+10*F+W)
                    ng+=1;print('GENERIC_GRAPH',p,(*abc,F,W),result,'attempt',at,flush=True)
        for i,case in enumerate(apars):
            result,at=retry(actual,case,p,9089+100*i);na+=1;nl+=result[-1] is not None
            print('ACTUAL',p,result,'attempt',at,flush=True)
    print('ALL_CHECKS',ni,ng,na,nl,flush=True)
if __name__=='__main__':main()
