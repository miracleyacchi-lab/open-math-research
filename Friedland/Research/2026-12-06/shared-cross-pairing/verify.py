import numpy as np

def null(a,p):
    a=np.array(a,dtype=np.int64).copy()%p; nr,nc=a.shape;k=0;piv=[]
    for j in range(nc):
        ix=np.flatnonzero(a[k:,j])
        if not len(ix): continue
        i=k+int(ix[0]);a[[k,i]]=a[[i,k]];a[k]=a[k]*pow(int(a[k,j]),-1,p)%p
        f=a[:,j].copy();f[k]=0;a=(a-f[:,None]*a[k])%p;piv.append(j);k+=1
        if k==nr:break
    free=[j for j in range(nc) if j not in piv];z=np.zeros((len(free),nc),dtype=np.int64)
    for i,j in enumerate(free):z[i,j]=1;z[i,piv]=-a[:k,j]%p
    return z

def rank(a,p):return np.asarray(a).shape[1]-len(null(a,p))
def outer(x,y):return np.outer(x,y).ravel()
def tangent(x,y):return np.vstack([np.kron(np.eye(len(x),dtype=np.int64),y[None,:]),np.kron(x[None,:],np.eye(len(y),dtype=np.int64))])
def cross(x,y,a,b):return np.array([outer(x[a],y[b]),outer(x[b],y[a])])
def arithmetic(U,V,d=None):
    d=U+V-2 if d is None else d;r=U*V-d+1
    for k in range(1,r//(d+1)+1):
        if (r-k)%2:continue
        t=(r-k)//2;n=t+k
        if not (t>0 and k*d<=2*t and n>=V+1):continue
        S=U+V;u=U+1;v=V+1
        if r!=(n*u*v+n+S-1)//(n+S):continue
        yield n,r,t,k,d,max(0,k*((d+1)//2)-t)

def constrained(U,V,p,rng,d=None):
    d=U+V-2 if d is None else d; assert d%2;m=(d-1)//2;r=U*V-d+1
    s=int(U==4);B=V-1;C=r-1-B
    assert B>=4*s+2 and C>=4*(m-s)+1
    # h1,h2, shared B0/C0 endpoints, then two sets of m private pairs
    types=['h1','h2','B','C'];groups=[]
    for _ in range(2):
        pairs=[]
        for j in range(m):
            pairs.append((len(types),len(types)+1));types+=['B' if j<s else 'C']*2
        groups.append(pairs)
    types+=['B']*(B+1-sum(a!='C' for a in types));types+=['C']*(r-len(types))
    assert len(types)==r and sum(a!='C' for a in types)==B+1
    x=rng.integers(1,p,size=(r,U+1));y=rng.integers(1,p,size=(r,V+1))
    for i,typ in enumerate(types):
        if typ=='C':x[i,1]=y[i,1]=0
        else:x[i,0]=y[i,0]=0
        if typ=='h1':y[i,1]=0
        if typ=='h2':x[i,1]=0
    E=np.array([outer(a,b) for a,b in zip(x,y)])%p
    assert rank(E,p)==r
    lines=[]
    for h,group in enumerate(groups):
        L=null(np.vstack([E,tangent(x[h],y[h])]+[cross(x,y,a,b) for a,b in group]),p)
        assert len(L)==1,(U,V,h,len(L))
        lines.append(L@cross(x,y,2,3).T%p)
    assert rank(np.vstack(lines),p)==2

def full(u,v,n,p,rng,literal=True):
    S=u+v-2;r=(n*u*v+n+S-1)//(n+S);t=r-n;k=n-t;d=u*v-r-S;m=(d+1)//2
    assert 0<d<=S-2 and k*d<=2*t
    x=rng.integers(1,p,size=(r,u));y=rng.integers(1,p,size=(r,v));E=np.array([outer(a,b) for a,b in zip(x,y)])%p
    assert rank(E,p)==r
    K=[null(np.vstack([E,tangent(x[h],y[h])]),p) for h in range(t,n)]
    assert all(len(L)==d for L in K)
    C=[cross(x,y,a,n+a) for a in range(t)]
    # pcount pairs of unmatched rows share one mark, all other allocations disjoint.
    pcount=max(0,k*m-t); assert 2*pcount<=k
    M=np.zeros((k*d,2*t),dtype=np.int64);support=[[] for _ in range(k)];a=0
    for i in range(pcount):
        for h in (2*i,2*i+1):
            support[h]+=list(range(a,a+m-1));a+=m-1
        support[2*i].append(a);support[2*i+1].append(a);a+=1
    for h in range(2*pcount,k):support[h]+=list(range(a,a+m));a+=m
    assert a<=t
    for h,J in enumerate(support):
        for a in J:M[h*d:(h+1)*d,2*a:2*a+2]=K[h]@C[a].T%p
    assert rank(M,p)==k*d
    if not literal:return r,pcount
    # Actual original factors at eps=1; if singular at 1 search other nonzero eps.
    for eps in [1,2,3]:
        z=np.zeros((r,n),dtype=np.int64);z[:n]=np.eye(n,dtype=np.int64)
        for a in range(t):z[n+a,a]=1
        for h,J in enumerate(support):
            for a in J:z[n+a,t+h]=eps
        J=[]
        for i in range(r):
            J.append(np.kron(np.eye(n,dtype=np.int64),E[i:i+1]))
            J.append(np.kron(z[i:i+1],tangent(x[i],y[i])))
        if rank(np.vstack(J),p)==n*u*v:return r,pcount,eps
    raise AssertionError('literal failed')

if __name__=='__main__':
    cases=[];paired=0;total=0;bad=0
    for U in range(4,61):
        for V in range(U,101):
            for n,r,t,k,d,P in arithmetic(U,V):
                total+=1;paired+=bool(P)
                assert (U//2)*(V//2)>=(d+1)//2 and U*V-d>=2*((d+1)//2)
                if P:
                    assert d%2 and 2*P<=k
                    if U==4:assert V>=7 and V%2==1
                    else:
                        assert (U-1)*(V-2)-2*(d-1)>=V-U
                        assert U*V-d-(V-1)>=2*(d-1)+1
                        assert (U//2)*((V-1)//2)>=(d-1)//2
                        assert ((U-1)//2)*(V//2)>=(d-1)//2
                    cases.append((U+1,V+1,n))
    print('arithmetic',total,'need shared pairs',paired,flush=True)
    total2=paired2=0;small=set();general=[]
    for U in range(4,26):
        for V in range(U,51):
            for d in range(2,U+V-1):
                for n,r,t,k,d,P in arithmetic(U,V,d):
                    total2+=1;paired2+=bool(P)
                    if not P:continue
                    if (U==4 and V<=6) or (U==5 and V<=6):small.add((U,V,d,n));continue
                    if U==4:
                        assert V>=7 and d>=3 and (d-3)//2<=(V-1)//2
                    else:
                        assert (U-1)*(V-2)>=2*(d-1)+V-U
                        assert U*V-d-(V-1)>=2*(d-1)+1
                        assert (U//2)*((V-1)//2)>=(d-1)//2 and ((U-1)//2)*(V//2)>=(d-1)//2
                    general.append((U+1,V+1,n,d))
    assert small=={(4,4,5,7)}
    print('general kd<=2t arithmetic',total2,'need shared pairs',paired2,'small exception',sorted(small),flush=True)
    for p in [1009,1013]:
        rng=np.random.default_rng(471+p)
        tests=[(4,7),(4,9),(4,13),(5,8),(5,10),(6,7),(6,9),(7,8),(8,9)]
        for U,V in tests:constrained(U,V,p,rng)
        for U,V,d in [(4,8,7),(5,7,5),(6,6,7),(7,8,9)]:constrained(U,V,p,rng,d)
        print('constrained actual pairs',p,len(tests)+4,flush=True)
        selected=sorted(set(cases),key=lambda x:x[0]*x[1]*x[2])[:3]
        for i,(u,v,n) in enumerate(selected):print('literal' if i==0 else 'compressed',p,(u,v,n),full(u,v,n,p,rng,literal=(i==0)),flush=True)
        # The one small exceptional case uses an ordinary full tangent witness,
        # not the shared-cross certificate.
        u=v=5;n=7;r=12
        x=rng.integers(1,p,size=(r,u));y=rng.integers(1,p,size=(r,v));z=rng.integers(1,p,size=(r,n));J=[]
        for i in range(r):
            J.append(np.kron(np.eye(n,dtype=np.int64),outer(x[i],y[i])[None,:]))
            J.append(np.kron(z[i:i+1],tangent(x[i],y[i])))
        assert rank(np.vstack(J),p)==175
        print('small exceptional literal',p,(5,5,7),175,flush=True)
        for u,v,n,d in sorted(general,key=lambda x:x[0]*x[1]*x[2])[:3]:
            print('general compressed',p,(u,v,n,d),full(u,v,n,p,rng,literal=False),flush=True)
