"""Exact literal projected-pair and derivative checks; no floating point rank."""
import numpy as np
from math import ceil
from itertools import product


def rref(A,p):
    A=np.array(A,dtype=np.int64,copy=True)%p
    piv=[]; i=0
    for j in range(A.shape[1]):
        nz=np.flatnonzero(A[i:,j])
        if not len(nz): continue
        ii=i+nz[0]; A[[i,ii]]=A[[ii,i]]
        A[i]=(A[i]*pow(int(A[i,j]),-1,p))%p
        ids=np.arange(A.shape[0])!=i
        A[ids]=(A[ids]-A[ids,j,None]*A[i])%p
        piv.append(j); i+=1
        if i==A.shape[0]:break
    return A,piv

def rank(A,p):return len(rref(A,p)[1])
def ker(A,p):
    R,piv=rref(A,p); free=[j for j in range(R.shape[1]) if j not in piv]
    N=np.zeros((len(free),R.shape[1]),dtype=np.int64)
    for i,j in enumerate(free):
        N[i,j]=1;N[i,piv]=-R[:len(piv),j]%p
    return N

def inv(A,p):
    n=len(A); R,piv=rref(np.column_stack([A,np.eye(n,dtype=np.int64)]),p)
    assert piv==list(range(n));return R[:,n:]
def unit(n,i):return np.eye(n,dtype=np.int64)[i]

def line_chart(d,w,k):
    """q=1, all w. Allocate batches of up to w independent covectors."""
    F=np.zeros((1,d,w),dtype=np.int64); F[0,0,0]=1
    jmap={};special=set();slot={}
    for i in range(1,d):
        l,pos=divmod(i-1,w); slot[i]=l
        if pos==w-1: special.add(i);jmap[i]=1
        else:jmap[i]=pos+1
        F[0,i,jmap[i]]=1
    X=[];V=[];L=[];sel=[]
    def add(x,v,l=None,weight=None,i=None):
        X.append(x);V.append(v);L.append(np.zeros(k,dtype=np.int64) if l is None else unit(k,l))
        if l is not None:sel.append((len(X)-1,i,weight))
    for i,j in product(range(d),range(w)):
        if (i,j)==(0,0) or (i and j==jmap[i]) or (i in special and j==0):continue
        add(unit(d,i),unit(w,j),slot[i] if i and j==0 else None,1,i)
    for i,j in jmap.items():
        add(unit(d,i)+unit(d,0),unit(w,j)-unit(w,0))
        if i in special:add(unit(d,i)-unit(d,0),unit(w,j)+unit(w,0),slot[i],None,i)
    return np.array(X),np.array(V),np.array(L),F,np.eye(d,dtype=np.int64)[1:],sel

def pencil_chart(q,h,k,p):
    """w=2; h=d-q is kernel dimension. Full-rank witnesses when h=1 or q=2."""
    d=q+h; F=np.zeros((q,d,2),dtype=np.int64);X=[];V=[]
    if h==1:
        for j in range(q):F[j,j,1]=1;F[j,j+1,0]=-1
        for z in range(1,q+3):
            X.append([pow(z,j,p) for j in range(d)]);V.append([1,z])
        K=np.eye(d,dtype=np.int64)[[0]]; chosen=list(range(q))
    else:
        assert q==2 and h>=2
        F[0,0,1]=1;F[0,1,0]=-1;F[1,2,1]=1;F[1,3,0]=-1
        for z,b in enumerate([0,0,1,1,2,3],1):
            X.append([1,z,b,b*z]+[0]*(d-4));V.append([1,z])
        chosen=[0,1,2,3]
        for j in range(4,d):
            for a in range(2):
                z=len(X)+1;x=unit(d,j)+unit(d,2*a)+z*unit(d,2*a+1)
                chosen.append(len(X));X.append(x);V.append([1,z])
        K=np.eye(d,dtype=np.int64)[[0,2]+list(range(4,d))]
    L=np.zeros((len(X),k),dtype=np.int64)
    for j,i in enumerate(chosen):L[i,j//2]=1
    return np.array(X),np.array(V),L,F,K,chosen

def check(X,V,L,F,K,p):
    t,d=X.shape;w=V.shape[1];k=L.shape[1];q=F.shape[0];h=len(K)
    M=(X[:,:,None]*V[:,None,:]).reshape(t,d*w)%p
    assert t==d*w-q and rank(M,p)==t
    assert not np.any(M@F.reshape(q,-1).T%p)
    ev=F[:,:,0];assert rank(ev,p)==q and not np.any(K@ev.T%p)
    piv=rref(ev,p)[1]
    N=np.array([np.outer(unit(d,i),unit(w,0)).ravel() for i in piv])
    Q=np.vstack([M,N]); Qi=inv(Q,p)
    # Row index = actual rank-one equation; RHS is F_alpha(x_i,S a_i).
    # Flatten columns in order (alpha, W coordinate, Y coordinate).
    E=np.einsum('qdw,td->tqw',F,X)%p
    rhs=(E[:,:,:,None]*L[:,None,None,:]).reshape(t,q*w*k)%p
    J=(Qi@np.vstack([rhs,np.zeros((q,q*w*k),dtype=np.int64)])%p).reshape(d,w,q,w,k)
    diff=np.einsum('hd,dqwl->q h w l',K,J[:,0,:,:,:],optimize=True).reshape(q*h,w*k)%p
    # Independent representation calculation: express K_j tensor f0 in rank-one basis.
    C=np.array([np.outer(v,unit(w,0)).ravel() for v in K])@Qi%p
    assert not np.any(C[:,t:]); C=C[:,:t]
    assert not np.any((C@M-np.array([np.outer(v,unit(w,0)).ravel() for v in K]))%p)
    expected=np.einsum('ht,tqw,tl->qhwl',C,E,L,optimize=True).reshape(q*h,w*k)%p
    assert np.array_equal(diff,expected)
    return rank(diff,p),rank(np.einsum('ht,tq->qht',C,E[:,:,min(1,w-1)]).reshape(q*h,t),p)

def random_chart(d,w,q,k,p,rng):
    t=d*w-q
    for attempt in range(20):
        X=rng.integers(0,p,(t,d),dtype=np.int64);V=rng.integers(0,p,(t,w),dtype=np.int64)
        M=(X[:,:,None]*V[:,None,:]).reshape(t,-1)%p
        F=ker(M,p).reshape(-1,d,w)
        if len(F)!=q or rank(F[:,:,0],p)!=q:continue
        K=ker(F[:,:,0],p);L=rng.integers(0,p,(t,k),dtype=np.int64)
        return check(X,V,L,F,K,p)[0]
    raise RuntimeError('no valid random chart')

if __name__=='__main__':
    n1=n2=neg=0
    for p in (1009,1013):
        for d in (2,3,4,5,6,9,12,17,25):
            for w in (2,3,4,5,7):
                k=ceil((d-1)/w);X,V,L,F,K,_=line_chart(d,w,k)
                r,_=check(X,V,L,F,K,p);assert r==d-1,(d,w,k,r)
                n1+=1
        for q,h in [(q,1) for q in range(1,19)]+[(2,h) for h in range(2,15)]:
            k=ceil(q*h/2);X,V,L,F,K,_=pencil_chart(q,h,k,p)
            r,span=check(X,V,L,F,K,p);assert r==q*h and span==q*h,(q,h,k,r,span)
            n2+=1
        rng=np.random.default_rng(90210+p)
        for q,h in [(3,2),(3,3),(4,2),(4,4),(5,3),(7,2),(2,3),(5,1)]:
            d=q+h;w=2;k=max(ceil(q*h/2),d)
            r=random_chart(d,w,q,k,p,rng);cap=min(q*h,2*k,d+h-2)
            assert r<=cap;print(f'projective bound GF{p}: q={q}, h={h}, k={k}, derivative={r}, cap={cap}',flush=True)
            neg+=1
        # Capacity obstruction, including one slot less than the minimum.
        for d,w in [(7,2),(9,3),(14,4),(18,5)]:
            k=ceil((d-1)/w)-1
            r=random_chart(d,w,1,k,p,rng);assert r<=k*w<d-1
            neg+=1
    print(f'PASS: q=1 literal charts {n1}; pencil charts {n2}; random capacity controls {neg}; every derivative checked entrywise by two formulas')

# Additional independent construction: two shared nodes are mixed in opposite
# directions, then separated by deterministic perturbation. This attains the
# projective image dimension even in the non-dominant cases.
def general_pencil(q,h,k,p):
    d=q+h; F=np.zeros((q,d,2),dtype=np.int64)
    if q==1:
        # Use the all-width rank-one normal chart; truncate lifts to k.
        X,V,L,F,K,_=line_chart(d,2,ceil(h/2));L=L[:,:k] if k<L.shape[1] else np.pad(L,((0,0),(0,k-L.shape[1])))
        return X,V,L,F,K
    if h==1:
        X,V,L,F,K,_=pencil_chart(q,h,ceil(q/2),p);L=L[:,:k] if k<L.shape[1] else np.pad(L,((0,0),(0,k-L.shape[1])))
        return X,V,L,F,K
    # First chain length q-1, second length 1, remaining constant chains.
    for j in range(q-1):F[j,j,1]=1;F[j,j+1,0]=-1
    F[q-1,q,1]=1;F[q-1,q+1,0]=-1
    K=np.eye(d,dtype=np.int64)[[0,q]+list(range(q+2,d))]
    def chain(j,z):
        x=np.zeros(d,dtype=np.int64)
        if j==0:x[:q]=[pow(z,i,p) for i in range(q)]
        else:x[q:q+2]=[1,z]
        return x
    # Start with repeated z=1,2. Mixed chain labels give opposite cross directions.
    # labels: (first chain amplitude, second chain amplitude, constant coordinate, z)
    spec=[(1,1,-1,1),(1,0,-1,2)]+[(1,0,-1,z) for z in range(3,q+2)]
    spec += [(0,1,-1,1),(1,1,-1,2),(0,1,-1,q+2)]
    for j in range(q+2,d):
        spec += [(1,0,j,q+3+2*(j-q-2)),(0,1,j,q+4+2*(j-q-2))]
    t=len(spec);assert t==d*2-q
    def make(eps):
        X=[];V=[]
        for i,(a,b,j,z) in enumerate(spec):
            z=(z+eps*(i+1))%p;x=a*chain(0,z)+b*chain(1,z)
            if j>=0:x+=unit(d,j)
            X.append(x%p);V.append([1,z])
        return np.array(X),np.array(V)
    cap=q+2*h-2; target=min(2*k,cap)
    for eps in range(0,40):
        X,V=make(eps);M=(X[:,:,None]*V[:,None,:]).reshape(t,-1)%p
        if rank(M,p)!=t:continue
        ev=F[:,:,0];piv=rref(ev,p)[1]
        N=np.array([np.outer(unit(d,i),unit(2,0)).ravel() for i in piv]);Qi=inv(np.vstack([M,N]),p)
        C=(np.array([np.outer(v,unit(2,0)).ravel() for v in K])@Qi%p)[:,:t]
        U=np.einsum('qd,td->qt',F[:,:,1],X)%p
        B=np.einsum('qt,ht->qht',U,C).reshape(q*h,t)%p
        cols=rref(B,p)[1]
        if eps==0:assert len(cols)==cap,(q,h,len(cols),cap)
        if len(cols)<cap or len(set(V[:,1]))!=t:continue
        L=np.zeros((t,k),dtype=np.int64)
        for j,i in enumerate(cols[:target]):L[i,j//2]=1
        return X,V,L,F,K
    raise RuntimeError('separation failed')

if __name__=='__main__':
    n=0
    for prime in (1009,1013):
        for q,h in [(1,9),(7,1),(2,7),(3,2),(3,4),(4,2),(4,5),(5,3),(8,2),(9,4),(12,6)]:
            cap=min(q*h,q+2*h-2)
            for k in sorted(set((1,ceil(cap/2),ceil(cap/2)+2))):
                X,V,L,F,K=general_pencil(q,h,k,prime)
                r,_=check(X,V,L,F,K,prime);assert r==min(2*k,cap),(q,h,k,r,cap)
                n+=1
    print(f'PASS: exact projective image dimension, including non-dominant cases: {n} literal charts')
if __name__=='__main__':
    m=0
    for prime in (1009,1013):
        for d,w in [(4,2),(7,3),(9,5),(14,4),(18,5),(25,7)]:
            for k in range(1,ceil((d-1)/w)+2):
                X,V,L,F,K,_=line_chart(d,w,ceil((d-1)/w));L=L[:,:k] if k<L.shape[1] else np.pad(L,((0,0),(0,k-L.shape[1])))
                r,_=check(X,V,L,F,K,prime);assert r==min(k*w,d-1)
                m+=1
    print(f'PASS: all-width q=1 exact image dimension, also below dominance: {m} literal charts')
