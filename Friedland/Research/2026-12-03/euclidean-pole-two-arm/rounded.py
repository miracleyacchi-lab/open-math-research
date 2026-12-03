"""Unequal Euclidean pole recursion and two-arm generic rank formula."""
from verify import rank, matrix_from_pairs
from dataclasses import dataclass
from math import gcd
import numpy as np

@dataclass
class Data:
    x:list; y:list; v:list; s:list; t:list; u:list
    B:np.ndarray; A:np.ndarray
    @property
    def shape(self):return len(self.u),len(self.v),len(self.x),len(self.s) # m,k,n,l

def valid(D,P):
    return (all(i%P for i in D.x+D.y+D.s+D.t) and all((i-j)%P for i in D.x for j in D.s) and all((i-j)%P for i in D.v for j in D.x) and all((i-j)%P for i in D.u for j in D.t))

def K(D,P):
    m,k,n,l=D.shape
    if m*k==0 or n*l==0:return np.zeros((m*k,n*l),np.int64)
    x,y,v,s,t,u=[np.asarray(i,np.int64)%P for i in (D.x,D.y,D.v,D.s,D.t,D.u)]
    inv1=np.array([[pow(int(j-i)%P,-1,P) for i in x] for j in v],dtype=np.int64)
    inv2=np.array([[pow(int(i-j)%P,-1,P) for j in t] for i in u],dtype=np.int64)
    f1=((-x[None,:,None]*y[None,:,None])%P*(v[:,None,None]-s[None,None,:])%P*inv1[:,:,None])%P
    f2=((t[None,None,:]*s[None,None,:])%P*(u[:,None,None]-y[None,:,None])%P*inv2[:,None,:])%P
    return (((f1[None]+f2[:,None])%P*D.B[:,None,:,None])%P*D.A[None,:,None,:]%P).reshape(m*k,n*l)

def choose(F,P):
    F={i%P for i in F}|{0};return next(i for i in range(1,P) if i not in F)

def base(m,k,n,l,P):
    # Identical low-line parameters within each group are allowed. With
    # x=1,y=1,s=2,t=3,u=4,v=2 the bracket is 18, nonzero at chosen primes.
    B=np.eye(m,n,dtype=np.int64);A=np.eye(k,l,dtype=np.int64)
    D=Data([1]*n,[1]*n,[2]*k,[2]*l,[3]*l,[4]*m,B,A)
    assert valid(D,P)
    assert rank(K(D,P),P)[0]==min(m*k,n*l) if m*k and n*l else True
    return D

def construct(m,k,n,l,P):
    if m*k==0 or n*l==0 or (m>=n and k>=l) or (m<=n and k<=l):return base(m,k,n,l,P),[]
    if m>n and l>k:
        d,steps=construct(m-n,k,n,l-k,P)
        h=choose(d.u+d.t+d.y,P);sn=choose(d.x,P)
        B=np.vstack([d.B,np.eye(n,dtype=np.int64)]);A=np.hstack([d.A,np.eye(k,dtype=np.int64)])
        for eta in range(1,P):
            D=Data(d.x,d.y,d.v,d.s+[sn]*k,d.t+[(h+eta*(n+j+1))%P for j in range(k)],d.u+[(h+eta*(i+1))%P for i in range(n)],B,A)
            if valid(D,P) and rank(K(D,P),P)[0]==min(m*k,n*l):return D,steps+[(m,k,n,l,'l',eta)]
    elif m<n and l<k:
        d,steps=construct(m,k-l,n-m,l,P)
        h=choose(d.v+d.x+d.s,P)
        B=np.hstack([d.B,np.eye(m,dtype=np.int64)]);A=np.vstack([d.A,np.eye(l,dtype=np.int64)])
        for eta in range(1,P):
            D=Data(d.x+[(h+eta*(l+j+1))%P for j in range(m)],d.y+[1]*m,d.v+[(h+eta*(i+1))%P for i in range(l)],d.s,d.t,d.u,B,A)
            if valid(D,P) and rank(K(D,P),P)[0]==min(m*k,n*l):return D,steps+[(m,k,n,l,'k',eta)]
    raise RuntimeError((m,k,n,l,P))

def pairs(D):
    m,k,n,l=D.shape;U=n+m;T=l+k;I=np.eye(U,dtype=np.int64);J=np.eye(T,dtype=np.int64);M=[];N=[]
    for b in range(l):M.append((np.array([D.s[b],D.t[b],1]),J[b].copy()))
    for j in range(k):
        M.append((np.array([0,1,0]),J[l+j].copy()));z=J[l+j].copy();z[:l]=D.A[j,:];M.append((np.array([D.v[j],0,1]),z))
    for a in range(n):N.append((np.array([D.x[a],D.y[a],1]),I[a].copy()))
    for i in range(m):
        N.append((np.array([1,0,0]),I[n+i].copy()));y=I[n+i].copy();y[:n]=D.B[i,:];N.append((np.array([0,D.u[i],1]),y))
    return M,N

def core(a,U,T,p,q,P):
    """Explicit construction at either nearest budget; T<=p<=(a-1)T."""
    d,k=divmod(p,T);I=np.eye(U,dtype=np.int64);J=np.eye(T,dtype=np.int64);E=np.eye(a,dtype=np.int64)
    if k==0:
        assert q==(a-d)*U
        return [(E[i],J[j]) for i in range(d) for j in range(T)],[(E[i],I[j]) for i in range(d,a) for j in range(U)]
    n=(a-d)*U-q;m=U-n;l=T-k;assert 0<=n<=U
    D,_=construct(m,k,n,l,P);M,N=pairs(D)
    def emb(x):
        z=np.zeros(a,dtype=np.int64);z[d-1:d+2]=x;return z
    return ([(E[i],J[j]) for i in range(d-1) for j in range(T)]+[(emb(x),z) for x,z in M],[(emb(x),y) for x,y in N]+[(E[i],I[j]) for i in range(d+2,a) for j in range(U)])

def expected(a,U,T,p,q):
    p=min(p,a*T);q=min(q,a*U)
    if a==1:return U*p+T*q-p*q
    if p<T:return T*q+p*min(U,a*U-q)
    if q<U:return U*p+q*min(T,a*T-p)
    return min(a*U*T,U*p+T*q)

def random_pair(a,U,T,p,q,P,seed):
    rng=np.random.default_rng(seed)
    M=[(rng.integers(P,size=a),rng.integers(P,size=T)) for _ in range(p)]
    N=[(rng.integers(P,size=a),rng.integers(P,size=U)) for _ in range(q)]
    if p+q==0:return np.zeros((a*U*T,0),np.int64)
    return matrix_from_pairs(a,U,T,M,N,P)

def local(a,b,t,p,R,P,seed):
    rng=np.random.default_rng(seed);x=rng.integers(P,size=(R,a));y=rng.integers(P,size=(R,b));z=rng.integers(P,size=(p,t));I=np.eye(a,dtype=np.int64);J=np.eye(b,dtype=np.int64);K0=np.eye(t,dtype=np.int64);parts=[]
    for i in range(R):
        if i<p:parts.extend([np.einsum('ai,b,t->abti',I,y[i],z[i]).reshape(a*b*t,a),np.einsum('a,bi,t->abti',x[i],J,z[i]).reshape(a*b*t,b)])
        parts.append(np.einsum('a,b,ti->abti',x[i],y[i],K0).reshape(a*b*t,t))
    return np.column_stack(parts)%P

def main():
    print('numpy',np.__version__)
    for P in (1009,1013):
        count=0;max_eta=0
        for m in range(1,9):
            for k in range(1,9):
                for n in range(1,9):
                    for l in range(1,9):
                        D,steps=construct(m,k,n,l,P);assert rank(K(D,P),P)[0]==min(m*k,n*l);count+=1
                        max_eta=max([max_eta]+[e[-1] for e in steps])
        print('unequal reduced',P,count,'max_eta',max_eta,flush=True)
        for a,U,T,p in [(3,3,5,7),(3,7,5,7),(3,4,11,16),(3,11,4,6),(4,5,7,10),(4,7,11,26),(5,8,13,33),(6,5,12,44),(3,1,8,11),(3,9,1,1)]:
            for q in sorted({a*U-p*U//T,a*U-(p*U+T-1)//T}):
                M,N=core(a,U,T,p,q,P);assert len(M)==p and len(N)==q
                J=matrix_from_pairs(a,U,T,M,N,P);rr,_=rank(J,P);assert rr==min(a*U*T,p*U+q*T)
                print('actual rounded',P,(a,U,T,p,q),J.shape,rr,flush=True)
        count=0
        for a,U,T in [(1,2,3),(2,2,3),(3,2,3),(3,3,4),(4,2,3),(4,3,2)]:
            for p in range(a*T+2):
                for q in range(a*U+2):
                    target=expected(a,U,T,p,q)
                    for seed in range(3):
                        J=random_pair(a,U,T,p,q,P,seed);rr,_=rank(J,P)
                        assert rr<=target
                        if rr==target:break
                    assert rr==target,(a,U,T,p,q,rr,target);count+=1
        print('all regimes',P,count,flush=True)
        for a,b,t,p,R in [(4,5,7,10,10),(4,6,7,10,13),(4,9,7,10,21),(4,12,7,10,28),(5,8,11,16,24),(5,9,11,16,28)]:
            for seed in range(5):
                J=local(a,b,t,p,R,P,seed);rr,_=rank(J,P)
                if rr==a*b*t:break
            assert rr==a*b*t,(a,b,t,p,R,rr)
            print('actual local',P,(a,b,t,p,R),J.shape,rr,'seed',seed,flush=True)
    print('ALL_CHECKS_PASSED')
if __name__=='__main__':main()
