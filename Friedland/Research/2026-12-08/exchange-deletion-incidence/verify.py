import numpy as np

def ceildiv(a,b): return (a+b-1)//b
def reserve(a): return a*a//128 if a>=100 else 1
def criteria(a,m,s):
    q=s//a;u=m-2*q;d=2+a%2
    return u>=0 and (2*(s-q)>=(m-q)*(m-q+1) or 2*(s-d*q)>=u*(m+1))
def budget():
    cases=0
    for a in range(9,100):
        U=a//2+1;assert a-3-U>0
        T=ceildiv((a-2)*U,a-3-U)
        for m in range(a,max(a,T)):
            r=ceildiv(a*m*m,a+2*m-2);assert criteria(a,m,r-1);cases+=1
    print('complete finite remainder',cases,flush=True)
    for c2,c1,c0 in [(9463,-609664,-294912),(29,-510,128)]:
        assert c2>0 and 200*c2+c1>0 and 10000*c2+100*c1+c0>0
        print('polynomial positive on a>=100:',c2,c1,c0,flush=True)
    controls=0
    for a in list(range(9,151))+[200,257,501,1001]:
        for m in range(a,4*a+1):
            r=ceildiv(a*m*m,a+2*m-2);l=reserve(a)
            assert criteria(a,m,r-l) and 1<=l<=r-a+1 and 2*r<=a*m
            controls+=1
    print('additional finite controls',controls,flush=True)
def rref(M,p):
    M=np.array(M,dtype=np.int64,copy=True)%p;nr,nc=M.shape;piv=[];j=0
    for i in range(nc):
        if j==nr:break
        nz=np.flatnonzero(M[j:,i])
        if not len(nz):continue
        k=j+int(nz[0]);M[[j,k]]=M[[k,j]];M[j,i:]=M[j,i:]*pow(int(M[j,i]),-1,p)%p
        c=M[:,i].copy();c[j]=0;M[:,i:]=(M[:,i:]-c[:,None]*M[j,i:])%p;piv.append(i);j+=1
    return M,piv
def rank(M,p):return len(rref(M,p)[1])
def null(M,p):
    R,piv=rref(M,p);n=M.shape[1];free=[i for i in range(n) if i not in set(piv)];Z=np.zeros((n,len(free)),dtype=np.int64)
    if free:Z[free,range(len(free))]=1;Z[piv,:]=-R[:len(piv),free]%p
    assert not np.any(M@Z%p);return Z
def run(a,m,p):
    r=ceildiv(a*m*m,a+2*m-2);rng=np.random.default_rng(6120801+a*100+m)
    X=rng.integers(1,p,(r,a));W=rng.integers(1,p,(r,m));B=np.eye(m,dtype=np.int64);A=np.eye(a,dtype=np.int64)
    sj,sk=np.triu_indices(m);aj,ak=np.triu_indices(m,1)
    def sym(v,w):return v[sj]*w[sk]+w[sj]*v[sk]
    def alt(v,w):return v[aj]*w[ak]-w[aj]*v[ak]
    def prod(x,z):return np.outer(x,z).ravel()%p
    S=[];K=[]
    for x,w in zip(X,W):
        S.extend(prod(e,w[sj]*w[sk]) for e in A);S.extend(prod(x,sym(v,w)) for v in B[1:]);K.extend(prod(x,alt(v,w)) for v in B[1:])
    S=np.array(S).T;K=np.array(K).T;n=a+m-1;N=null(S,p);L=null(K.T,p).T
    delta=a*m*(m-1)//2-r*(m-1);sig=r*(a+2*m-2)-a*m*m
    assert N.shape[1]==delta+sig and L.shape[0]==delta
    radial=[];single=[]
    for i,(x,w) in enumerate(zip(X,W)):
        Ni=N[i*n:(i+1)*n,:];assert rank(Ni,p)==n
        for u in B:
            radial.append(L@np.array([prod(e,alt(u,w)) for e in A]).T%p)
            if i<2:
                Q=L@np.array([prod(e,alt(u,w)) for e in A]+[prod(x,alt(u,v)) for v in B[1:]]).T%p
                qr=rank(Q,p);assert qr<=a+m-3 and rank(Q@Ni%p,p)==qr
                if np.array_equal(u,B[0]):single.append(qr)
    common=rank(np.concatenate(radial,axis=1),p);assert common==delta
    U=rng.integers(0,p,(r,m));blocks=[np.array([prod(e,alt(u,w)) for e in A]+[prod(x,alt(u,v)) for v in B[1:]]).T for x,w,u in zip(X,W,U)]
    H=L@np.concatenate(blocks,axis=1)%p@N%p
    print(f'GF({p}) {a}x{m}x{m}: r={r}, delta={delta}, slack={sig}, deletion_blocks={r}, common_radial_rank={common}, first_jet_rank={rank(H,p)}, one_slot={single}',flush=True)
if __name__=='__main__':
    budget()
    for p in (1009,1013):
        for a,m in ((9,9),(9,15),(11,11)):
            run(a,m,p)
