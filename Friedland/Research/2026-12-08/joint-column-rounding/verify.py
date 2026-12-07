"""Exact finite-field controls for joint rounding; no finite-to-infinite inference."""
import numpy as np


def rref(a,p):
    a=np.array(a,dtype=np.int64,copy=True)%p
    m,n=a.shape; piv=[]; j=0
    for k in range(n):
        z=np.flatnonzero(a[j:,k])
        if not len(z): continue
        z=int(z[0])+j; a[[j,z]]=a[[z,j]]
        a[j]=a[j]*pow(int(a[j,k]),-1,p)%p
        v=a[:,k].copy();v[j]=0
        a=(a-v[:,None]*a[j])%p
        piv.append(k);j+=1
        if j==m: break
    return a,piv

def null(a,p):
    r,pi=rref(a,p); n=r.shape[1]; free=[j for j in range(n) if j not in pi]
    out=np.zeros((n,len(free)),dtype=np.int64)
    out[free,np.arange(len(free))]=1
    if pi: out[pi,:]=-r[:len(pi),free]%p
    return out

def rank(a,p):return len(rref(a,p)[1])
def outer(x,y):return np.outer(x,y).reshape(-1)
def ev(N,y,d,b,p):return (np.einsum('abk,b->ak',N.reshape(d,b,-1),y))%p

def derivative(d,b,t,p):
    n=d*b-t;k,q=divmod(n,d);w=b-k
    if not q:return None
    assert k>=d-q and w>=max(2,q)
    A=np.eye(d,dtype=np.int64); W=np.eye(w,dtype=np.int64);U=np.eye(k,dtype=np.int64)
    shift={i:(i+1)%q if q>=2 else 1 for i in range(q)}
    inverse={j:i for i,j in shift.items()}
    X=[];V=[];Y=[]
    for j in range(w):
        for i in range(d):
            if i==j and i<q:continue
            mixed=i>=q and j in inverse
            X.append(A[i]+A[inverse[j]] if mixed else A[i]);V.append(W[j]);Y.append(U[i-q] if mixed else np.zeros(k,dtype=np.int64))
    X,V,Y=map(np.array,(X,V,Y));R=np.array([outer(x,v) for x,v in zip(X,V)])
    piv=np.array([i*w+i for i in range(q)]); Q=np.eye(d*w,dtype=np.int64)[piv]
    M=np.vstack([R,Q]); assert len(R)==t and rank(M,p)==d*w
    # RHS for derivatives of the q normalized conormal basis matrices.
    rhs=[]
    for alpha in range(q):
        for z in range(d-q):
            S=np.zeros((w,k),dtype=np.int64);S[alpha,z]=1
            RHS=np.column_stack([X[:,i]*(Y@S.T)[:,i] for i in range(q)])%p
            rhs.append(np.vstack([RHS,np.zeros((q,q),dtype=np.int64)]))
    B=np.concatenate(rhs,axis=1)
    RR,pi=rref(np.hstack([M,B]),p);assert pi==list(range(d*w))
    out=RR[:,d*w:].reshape(d,w,q,-1).sum(axis=1)[q:,:,:].reshape((d-q)*q,-1)%p
    assert rank(out,p)==q*(d-q)
    return q*(d-q)

def fixture(d,b,h,u,p,seed):
    t=(d-1)*(b-1)+1-h;c=t+u;n=d*b-t;k,q=divmod(n,d)
    rng=np.random.default_rng(seed);X=rng.integers(0,p,(t,d));Y=rng.integers(0,p,(t,b));ystar=rng.integers(0,p,b)
    R=np.array([outer(x,y) for x,y in zip(X,Y)]);L=null(R,p);assert L.shape[1]==n
    A=np.eye(d,dtype=np.int64);B=np.eye(b,dtype=np.int64)
    normals=[]
    for x,y in zip(X,Y):
        N=null(np.vstack([R,[outer(x,v) for v in B],[outer(v,y) for v in A]]),p);assert N.shape[1]==h;normals.append(N)
    Ns=normals+[L]*u;offs=np.cumsum([0]+[N.shape[1] for N in Ns]);D=int(offs[-1]);assert D==t*h+n*u
    m=d//h;full=t//m;s=t%m
    probes=[]
    for j in range(full):
        z=np.zeros(c,dtype=np.int64);z[j*m:(j+1)*m]=1;probes.append((ystar,z))
    for j in range(u):
        YY=rng.integers(0,p,(k,b))
        for y in YY:
            z=np.zeros(c,dtype=np.int64);z[t+j]=1;probes.append((y,z))
    # The proof uses dominant Y choices to choose transverse, balanced residual images.
    # This random actual-factor control samples them and uses general final z coefficients.
    rest=s*h+q*u
    for j in range((rest+d-1)//d):
        z=np.zeros(c,dtype=np.int64);z[full*m:t]=rng.integers(1,p);z[t:]=rng.integers(1,p,u)
        probes.append((ystar,z))
    def matrix(y,z):return np.hstack([int(zj)*ev(N,y,d,b,p)%p for N,zj in zip(Ns,z)])
    rows=[]
    for i,(y,z) in enumerate(probes,1):
        rows.append(matrix(y,z));got=rank(np.vstack(rows),p);assert got==min(d*i,D),(d,b,h,u,p,i,got,min(d*i,D))
    assert len(probes)==(D+d-1)//d
    # Independent direct literal Jacobian for manageable dimensions; no conormal reduction.
    direct=False
    if d*b*c<=500:
        eye=np.eye(c,dtype=np.int64);cols=[]
        for i,(x,y) in enumerate(zip(X,Y)):
            z=eye[i]
            cols.extend(np.einsum('a,b,c->abc',v,y,z).reshape(-1) for v in A)
            cols.extend(np.einsum('a,b,c->abc',x,v,z).reshape(-1) for v in B)
            cols.extend(np.einsum('a,b,c->abc',x,y,v).reshape(-1) for v in eye)
        assert rank(np.array(cols),p)==d*b*c-D
        for y,z in probes:cols.extend(np.einsum('a,b,c->abc',v,y,z).reshape(-1) for v in A)
        assert rank(np.array(cols),p)==d*b*c;direct=True
    return len(probes),direct,D

if __name__=='__main__':
    cases=[(2,4,1,1),(3,5,1,1),(3,6,1,10),(3,6,1,2),(3,6,1,3),(4,4,1,1),(4,7,2,2),(5,5,1,1),(5,5,1,3),(6,6,1,1),(6,10,2,2),(6,10,3,3),(7,7,1,1),(8,8,1,1),(8,13,4,4),(4,5,1,2)]
    total=direct=0
    for p in [1009,1013]:
        for i,(d,b,h,u) in enumerate(cases):
            t=(d-1)*(b-1)+1-h
            der=derivative(d,b,t,p)
            for attempt in range(10):
                try:
                    E,lit,D=fixture(d,b,h,u,p,123456+1000*i+attempt+p);break
                except AssertionError as exc:
                    print('RETRY',p,d,b,h,u,attempt,repr(exc),flush=True)
            else:raise RuntimeError('failed fixture')
            total+=E;direct+=lit
            print('PASS',p,'d,b,h,u',d,b,h,u,'t',t,'derivative',der,'D',D,'prefixes',E,'direct',lit,flush=True)
    for v in range(2,100):
        for s in range(10):
            b=3*v;l=3*s+1;t=2*b-2;n=b+2;g=(4+n*l)//3;a=3*g;c=(l+1)*t;r=g*t;E=(g-1)*t
            assert 3*g==4+n*l and a*b*c==r*(a+b+c-2) and b<=a<=c<=(a-1)*(b-1)
            assert 3*E==t+n*l*t and (t+2)//3+(n*l*t+2)//3==E+1
    print('PASS totals',total,'actual prefix ranks;',direct,'literal Jacobian initial/final pairs; 980 family arithmetic checks',flush=True)
