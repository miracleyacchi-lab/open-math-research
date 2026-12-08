"""Exact modular audit; symbolic proof, not finite extrapolation."""
from prior import rref,rank,null,outer,ev
import numpy as np

def chart(d,k,w,q,p):
    assert 0<q<d and w-1>=q and k*(w-1)>=q*(d-q)
    A=np.eye(d,dtype=np.int64); W=np.eye(w,dtype=np.int64)
    F=np.zeros((d,w,q),dtype=np.int64)
    for a in range(q): F[a,0,a]=1
    slots={}
    for i in range(q,d):
        for a in range(q):
            j=1+((i-q)*q+a)%(w-1);slots[i,j]=a;F[i,j,a]=1
    X=[];V=[];U=[]
    for i in range(d):
        for j in range(w):
            if i<q and j==0:continue
            a=slots.get((i,j))
            if a is not None:
                X.append(A[i]+A[a]);V.append(W[j]-W[0]);U.append(np.zeros(k,dtype=np.int64))
            else:
                X.append(A[i]);V.append(W[j]);U.append(np.array([pow(i+1,l,p) for l in range(k)],dtype=np.int64) if i>=q and j==0 else np.zeros(k,dtype=np.int64))
    X,V,U=map(np.array,(X,V,U));R=np.array([outer(x,v) for x,v in zip(X,V)])
    Q=np.eye(d*w,dtype=np.int64)[[i*w for i in range(q)]]
    M=np.vstack([R,Q]);assert len(R)==d*w-q
    assert np.all(R@F.reshape(d*w,q)%p==0)
    # Differentiate all actual pair constraints, then solve for derivative of normalized conormal.
    rhs=[]
    for j in range(w):
        for l in range(k):
            S=np.zeros((w,k),dtype=np.int64);S[j,l]=1
            RHS=np.einsum('ia,ib,abz->iz',X,U@S.T,F)%p
            rhs.append(np.vstack([RHS,np.zeros((q,q),dtype=np.int64)]))
    RR,pi=rref(np.hstack([M,np.concatenate(rhs,axis=1)]),p);assert pi==list(range(d*w))
    J=RR[:,d*w:].reshape(d,w,w*k,q)[q:,0,:,:].transpose(0,2,1).reshape((d-q)*q,-1)%p
    expected=np.zeros_like(J)
    for (i,j),a in slots.items():expected[(i-q)*q+a,j*k:(j+1)*k]=[pow(i+1,l,p) for l in range(k)]
    assert np.array_equal(J,expected) and rank(J,p)==q*(d-q)
    return q*(d-q)

class Incremental:
    def __init__(self,p):self.p=p;self.rows={}
    def add(self,mat):
        p=self.p
        for row in np.asarray(mat,dtype=np.int64)%p:
            v=row.copy()
            for j,x in self.rows.items():
                if v[j]:v=(v-v[j]*x)%p
            ix=np.flatnonzero(v)
            if len(ix):
                j=int(ix[0]);v=v*pow(int(v[j]),-1,p)%p;self.rows[j]=v
        return len(self.rows)

def fixture(d,b,h,u,p,seed,mode):
    t=(d-1)*(b-1)+1-h;c=t+u;n=d*b-t;k,q=divmod(n,d)
    assert q and b-k-1>=q and k*(b-k-1)>=q*(d-q)
    rng=np.random.default_rng(seed);X=rng.integers(0,p,(t,d));Y=rng.integers(0,p,(t,b));ystar=rng.integers(0,p,b)
    R=np.array([outer(x,y) for x,y in zip(X,Y)]);L=null(R,p);assert L.shape[1]==n
    A=np.eye(d,dtype=np.int64);B=np.eye(b,dtype=np.int64);Ns=[]
    for x,y in zip(X,Y):
        N=null(np.vstack([R,[outer(x,v) for v in B],[outer(v,y) for v in A]]),p);assert N.shape[1]==h;Ns.append(N)
    Ns += [L]*u;D=t*h+n*u;probes=[]
    def probe(y,indices,weights=None):
        z=np.zeros(c,dtype=np.int64);z[indices]=1 if weights is None else weights;probes.append((y,z))
    if mode=='sum':
        m=d//h;full=t//m
        for j in range(full):probe(ystar,list(range(j*m,(j+1)*m)))
        rem=list(range(full*m,t));pN=len(rem)*h
    else:
        m=d//(d-h);full=t//m;rem=list(range(full*m,t))
        for j in range(full):
            group=list(range(j*m,(j+1)*m))
            for i in group[1:]:probe(ystar,[i,group[0]],[1,-1])
        if rem:
            for i in rem[1:]:probe(ystar,[i,rem[0]],[1,-1])
            pN=d-(d-h)*len(rem);rem=rem[:1]
        else:pN=0
    for j in range(u):
        for y in rng.integers(0,p,(k,b)):probe(y,[t+j])
    rest=pN+q*u
    for _ in range((rest+d-1)//d):probe(ystar,rem+list(range(t,c)),rng.integers(1,p,len(rem)+u))
    assert len(probes)==(D+d-1)//d
    inc=Incremental(p)
    for i,(y,z) in enumerate(probes,1):
        M=np.hstack([int(zj)*ev(N,y,d,b,p)%p for N,zj in zip(Ns,z)])
        got=inc.add(M);assert got==min(d*i,D),(i,got,min(d*i,D))
    direct=False
    if d*b*c<=400:
        C=np.eye(c,dtype=np.int64);cols=[]
        for i,(x,y) in enumerate(zip(X,Y)):
            z=C[i];cols.extend(np.einsum('a,b,c->abc',v,y,z).reshape(-1) for v in A)
            cols.extend(np.einsum('a,b,c->abc',x,v,z).reshape(-1) for v in B)
            cols.extend(np.einsum('a,b,c->abc',x,y,v).reshape(-1) for v in C)
        assert rank(np.array(cols),p)==d*b*c-D
        for y,z in probes:cols.extend(np.einsum('a,b,c->abc',v,y,z).reshape(-1) for v in A)
        assert rank(np.array(cols),p)==d*b*c;direct=True
    return len(probes),direct,D

if __name__=='__main__':
    charts=sorted(set((d,k,w,q) for d in range(3,10) for k in range(1,4) for q in range(1,d) for w in [q+1,max(q+1,1+(q*(d-q)+k-1)//k)] if k*(w-1)>=q*(d-q) and d*w<=100));charts=charts[::4]
    cases=[]
    for d in range(3,8):
        for h in range(2,d):
            mode='sum' if d%h==0 else ('intersect' if d%(d-h)==0 else '')
            if not mode:continue
            for b in range(3,13):
                t=(d-1)*(b-1)+1-h;n=d*b-t;k,q=divmod(n,d);w=b-k
                if t>=d and q and w-1>=q and k*(w-1)>=q*(d-q) and k<d-q:
                    cases.append((d,b,h,2,mode));break
    print('chart cases',len(charts),'literal new-only cases',cases,flush=True)
    C=prefix=direct=retry=0
    for p in [1009,1013]:
        for d,k,w,q in charts:chart(d,k,w,q,p);C+=1
        print('PASS chart field',p,len(charts),flush=True)
        for i,(d,b,h,u,mode) in enumerate(cases):
            for attempt in range(5):
                try:E,lit,D=fixture(d,b,h,u,p,70121+100*i+p+attempt,mode);break
                except AssertionError as exc:retry+=1;print('RETRY',p,d,b,h,u,mode,attempt,repr(exc),flush=True)
            else:raise RuntimeError('fixture failed')
            prefix+=E;direct+=lit;print('PASS literal',p,d,b,h,u,mode,'D',D,'prefix',E,'direct',lit,flush=True)
    print('PASS totals',C,'chart derivatives',prefix,'literal prefix checks',2*direct,'direct Jacobian ranks',retry,'retries',flush=True)
