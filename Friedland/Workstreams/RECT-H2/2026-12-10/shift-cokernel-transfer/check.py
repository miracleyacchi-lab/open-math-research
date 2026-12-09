"""Exact finite-field controls for removing the pair bound in the two-shift jet.
The proof is analytic; this script checks the literal factors and their ranks.
"""
import numpy as np

def rref(M,p):
    A=np.array(M,dtype=np.int64)%p; m,n=A.shape; k=0; piv=[]
    for j in range(n):
        ix=np.flatnonzero(A[k:,j])
        if not len(ix):continue
        i=k+int(ix[0]);A[[k,i]]=A[[i,k]]
        A[k]=A[k]*pow(int(A[k,j]),-1,p)%p
        c=A[:,j].copy();c[k]=0
        A=(A-c[:,None]*A[k])%p
        piv.append(j);k+=1
        if k==m:break
    return A,piv

def rank(M,p):return len(rref(M,p)[1])
def inv(M,p):
    n=len(M);A,I=rref(np.c_[M,np.eye(n,dtype=np.int64)],p)
    assert I==list(range(n)) and np.array_equal(A[:,:n],np.eye(n,dtype=np.int64));return A[:,n:]
def null(M,p):
    A,I=rref(M,p);n=M.shape[1];J=[j for j in range(n) if j not in I];N=np.zeros((n,len(J)),np.int64)
    N[J,np.arange(len(J))]=1;N[I,:]=-A[:len(I),J]%p
    assert not np.any(M@N%p);return N

def params(b,c):
    r=(3*b*c+b+c)//(b+c+1);p=r-b;q=r-c;u=2*b-r;v=2*c-r;k=p-u;l=v-q
    return r,p,q,u,v,k,l

def bal(n,k):a,b=divmod(n,k);return [a+1]*b+[a]*(k-b)

def gate(b,c):
    r,p,q,u,v,k,l=params(b,c)
    if k<=0 or l<=0:return None
    s,ds=divmod(u,k);t,dt=divmod(q,l)
    S=[(s,k-ds),(s+1,ds)];T=[(t,l-dt),(t+1,dt)]
    K=sum(m*n*max(0,x-y) for x,m in S for y,n in T)
    return K<=r and s+bool(ds)<=4*t+1,K<=r,K

def ev(x,lo,hi,p):return np.array([[pow(int(z),e,p) for e in range(lo,hi+1)] for z in x],np.int64)

def right(x,q,l,p,perm=None):
    r=len(x);assert q<l<=2*q
    T=bal(q,l);assert T==[1]*q+[0]*(l-q)
    # q recipient groups of four nodes; l-q singleton donors.
    C=[];E=[];Em=[];Ep=[];o=0;V=np.zeros((r,r),np.int64);starts=[]
    for j,t in enumerate(T):
        d=3*t+1;starts.append(o);V[o:o+d,o:o+d]=ev(x[o:o+d],-1,3*t-1,p)
        C.extend(o+3*j+1 for j in range(t));Em.extend(o+3*j for j in range(t));Ep.extend(o+3*j+3 for j in range(t));E.extend(o+3*j for j in range(t+1));o+=d
    assert o==r
    for j in range(l-q):
        g=starts[q+j];i=starts[j];V[g,i:i+4]=ev(x[g:g+1],-1,2,p)[0]
    Q=V[:,C].T;B=inv(V,p).T[:,E];assert rank(np.r_[Q,Q*x],p)==2*q
    assert not np.any(Q@B%p) and not np.any(Q@(x[:,None]*B)%p)
    R1=(Q*ev(x,-1,-1,p).ravel())@B%p;R2=(Q*(x*x%p))@B%p
    assert np.array_equal(R1,np.eye(r,dtype=np.int64)[Em][:,E])
    assert np.array_equal(R2,np.eye(r,dtype=np.int64)[Ep][:,E])
    return Q,B,T,R1,R2

def detector(x,B,T,s,p):
    cols=[];o=0
    for t in T:
        for d in range(t,s):
            col=np.zeros(len(x),np.int64)
            for j in range(t+1):col=(col+(-1)**j*ev(x,3*(d-j),3*(d-j),p).ravel()*B[:,o+j])%p
            cols.append(col)
        o+=t+1
    return np.stack(cols,axis=1) if cols else np.zeros((len(x),0),np.int64)

def check(b,c,p,direct=False):
    r,pl,q,u,v,k,l=params(b,c);g=gate(b,c);assert g and not g[0] and g[1]
    S=bal(u,k);assert max(S)==2 and min(S)==1 and q<l<=2*q
    x=np.arange(1,r+1,dtype=np.int64);assert r<p and p%3==2
    Q,B,T,R1,R2=right(x,q,l,p)
    Ds={s:detector(x,B,T,s,p) for s in set(S)}
    for s,D in Ds.items():assert rank(D,p)==D.shape[1]
    # Full jet on the same dense weighted evaluation bases, fixed independent seeds.
    # The explicit sparse right witness proves rank on the unrestricted open;
    # dense right parameters let the left diagonal tests use arbitrary labels.
    rng=np.random.default_rng(20261210+10000*b+c)
    beta=rng.integers(0,1009,(r,l),dtype=np.int64)
    V=np.concatenate([beta[:,j,None]*ev(x,-1,3*t-1,p)%p for j,t in enumerate(T)],axis=1)
    C=[];E=[];o=0
    for t in T:
        C.extend(o+3*j+1 for j in range(t));E.extend(o+3*j for j in range(t+1));o+=3*t+1
    Q=V[:,C].T;B=inv(V,p).T[:,E]
    assert rank(np.r_[Q,Q*x],p)==2*q
    R1=(Q*ev(x,-1,-1,p).ravel())@B%p;R2=(Q*(x*x%p))@B%p
    D={s:detector(x,B,T,s,p) for s in set(S)}
    alpha=rng.integers(0,1009,(r,k),dtype=np.int64);ac=[];cols=[];des=[];p0=u0=0
    L1=np.zeros((pl,u),np.int64);L2=L1.copy()
    for i,s in enumerate(S):
        W=alpha[:,i,None]*ev(x,-1,3*s-1,p)%p;cols.append(W);ac.extend(W[:,3*j+1] for j in range(s))
        for e in range(-1,3*s):
            f=np.zeros(pl,np.int64)
            if e%3==2:f[p0+(e+1)//3]=1
            des.append(f)
        L1[p0:p0+s,u0:u0+s]=np.eye(s,dtype=np.int64);L2[p0+1:p0+s+1,u0:u0+s]=np.eye(s,dtype=np.int64)
        p0+=s+1;u0+=s
    A=np.stack(ac,axis=1);KL=np.concatenate(cols,axis=1);F=np.stack(des,axis=1);_,I=rref(KL.T,p);assert len(I)==KL.shape[1]
    P=np.zeros((pl,r),np.int64);P[:,I]=F@inv(KL[I],p)%p;N=null(KL.T,p);P=(P+rng.integers(0,1009,(pl,N.shape[1]),dtype=np.int64)@N.T)%p
    assert np.array_equal(P@KL%p,F) and rank(np.r_[P,P*x],p)==2*pl
    assert not np.any(P@A%p) and not np.any(P@(x[:,None]*A)%p)
    assert np.array_equal(P@(ev(x,-1,-1,p)*A%p)%p,L1) and np.array_equal(P@((x*x%p)[:,None]*A%p)%p,L2)
    diag=np.concatenate([alpha[:,i,None]*D[s]%p for i,s in enumerate(S)],axis=1);dr=rank(diag,p);assert dr==g[2]==diag.shape[1]
    if u*v<=600:
        cross=(np.einsum('ia,jb->ijab',L1,R1)+np.einsum('ia,jb->ijab',L2,R2)).reshape(pl*q,u*v)%p
        assert rank(cross,p)==u*v-g[2]
        assert rank(np.r_[np.einsum('ia,ib->iab',A,B).reshape(r,u*v)%p,cross],p)==u*v
    print('jet',b,c,r,p,'K',g[2],'sparse detectors',[(s,z.shape[1]) for s,z in Ds.items()],'dense diagonal',dr,flush=True)
    if direct:
        Y=null(P,p);Z=null(Q,p);w=np.array([(pow(int(t),5,p)-pow(int(t),-1,p))%p for t in x],np.int64);X=np.stack([np.ones_like(x),x,(x*x+w)%p],axis=1)
        cols=[]
        for xx,y,z in zip(X,Y,Z):
            cols.extend(np.einsum('i,j,k->ijk',d,y,z).ravel() for d in np.eye(3,dtype=np.int64));cols.extend(np.einsum('i,j,k->ijk',xx,d,z).ravel() for d in np.eye(b,dtype=np.int64));cols.extend(np.einsum('i,j,k->ijk',xx,y,d).ravel() for d in np.eye(c,dtype=np.int64))
        rk=rank(np.stack(cols,axis=1),p);assert rk==3*b*c;print('original',b,c,p,rk,flush=True)

if __name__=='__main__':
    cases=[(8,10),(11,14),(14,18),(16,20),(18,22),(20,25),(23,29),(26,33),(40,50),(54,67),(76,95),(100,125)]
    for b,c in cases:
        if not gate(b,c) or gate(b,c)[0] or not gate(b,c)[1]:print('outside',b,c,gate(b,c),flush=True);continue
        for p in (1013,1019):check(b,c,p,b<=16)
