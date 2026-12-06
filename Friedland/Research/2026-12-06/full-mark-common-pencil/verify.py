"""Exact common-pencil sampling/actual grouped check, seed 2026120611.
Python 3, NumPy, Numba. All elimination modulo prime; no negative mod->C inference.
"""
import numpy as np
from numba import njit
from modular import rank,null
from itertools import product

@njit
def insert(v,E,used,p):
    w=v.copy()%p
    for i in range(len(w)):
        if w[i]==0: continue
        if used[i]: w=(w-w[i]*E[i])%p
        else:
            # Fermat inverse via small integer exponentiation
            a=w[i]; b=p-2; c=1
            while b:
                if b%2: c=c*a%p
                a=a*a%p; b//=2
            E[i]=w*c%p;used[i]=True;return True
    return False

def rref_jac(X,Y,Z,p):
    n,u,v=X.shape[1],Y.shape[1],Z.shape[1]
    return np.concatenate([np.einsum('ia,ib,ic->iabc',a,b,c).reshape(-1,n*u*v) for x,y,z in zip(X,Y,Z) for a,b,c in [(np.eye(n,dtype=np.int64),np.tile(y,(n,1)),np.tile(z,(n,1))),(np.tile(x,(u,1)),np.eye(u,dtype=np.int64),np.tile(z,(u,1))),(np.tile(x,(v,1)),np.tile(y,(v,1)),np.eye(v,dtype=np.int64))]])%p

def groups(q,U,V,m,ellB,ellC,n,p,rng):
    A=U-q-ellB;B=V-q-ellC;assert A>=0 and B>=0 and A+B==m-2
    D=U*V;assert D==q*q+q*(n-2)+2
    IB=np.eye(U,dtype=np.int64);IC=np.eye(V,dtype=np.int64)
    W0=[np.outer(IB[i],IC[j]).ravel() for i in range(q) for j in range(q)]
    W0 += [np.outer(IB[i],IC[j]).ravel() for i in range(q,q+A) for j in range(q)]
    W0 += [np.outer(IB[i],IC[j]).ravel() for i in range(q) for j in range(q,q+B)]
    W0=np.array(W0);assert len(W0)==q*q+q*(m-2)
    L=rng.integers(0,p,(2,U,V));L[:, :q,:q+B]=0;L[:, :q+A,:q]=0
    assert rank(L.reshape(2,-1),p)==2
    E=np.zeros((D,D),np.int64);used=np.zeros(D,np.bool_)
    for w in W0:assert insert(w,E,used,p)
    outside=[];tries=0
    while len(outside)<q*(n-m):
        b=rng.integers(0,p,U);N=null(np.einsum('i,aij->aj',b,L)%p,p)
        if not len(N):continue
        c=rng.integers(0,p,len(N))@N%p
        tries+=1
        if insert(np.outer(b,c).ravel(),E,used,p):outside.append((b,c))
        if tries>20*D:raise AssertionError('probe generation failure')
    assert used.sum()==D-2
    assert np.all((E@L.reshape(2,-1).T)%p==0)
    S=np.array([rng.choice(np.arange(1,p),m,replace=False) for _ in range(q)])
    T=np.array([rng.choice(np.arange(1,p),m,replace=False) for _ in range(q)])
    wb=rng.integers(0,p,(q,m,A));wc=rng.integers(0,p,(q,m,B))
    Bf=np.zeros((q,n,U),np.int64);Cf=np.zeros((q,n,V),np.int64)
    for j in range(q):
        for h in range(m):
            Bf[j,h,j]=S[j,h];Cf[j,h,j]=T[j,h]
            Bf[j,h,q:q+A]=2*wb[j,h];Cf[j,h,q:q+B]=2*wc[j,h]
    for k,(b,c) in enumerate(outside):
        j,i=divmod(k,n-m);Bf[j,m+i]=3*b;Cf[j,m+i]=3*c
    # Independently check exact normalized difference first jet at each cluster row.
    for h in range(m):
        pred=(h-1)%m;cols=[]
        for j in range(q):
            for i in range(m):
                if i in (h,pred):continue
                xb=(wb[j,i]-wb[j,h])*pow(int((S[j,i]-S[j,h])%p),-1,p)-(wb[j,pred]-wb[j,h])*pow(int((S[j,pred]-S[j,h])%p),-1,p)
                xc=(wc[j,i]-wc[j,h])*pow(int((T[j,i]-T[j,h])%p),-1,p)-(wc[j,pred]-wc[j,h])*pow(int((T[j,pred]-T[j,h])%p),-1,p)
                w=np.zeros((U,V),np.int64);w[q:q+A,j]=xb;w[j,q:q+B]=xc;cols.append(w.ravel())
        if cols:assert rank(np.asarray(cols),p)==q*(m-2)
    return L,S,T,Bf%p,Cf%p,tries

def coeff_and_jac(L,y,z,alpha,beta,p):
    # Each coefficient has two components. Use full affine mark coordinates (alpha,y;beta,z).
    _,U,V=L.shape;q=len(alpha);D=2*q+1
    c=np.empty((D,2),np.int64);J=np.zeros((D,2,U+V+2*q),np.int64)
    c[0]=np.einsum('i,aij,j->a',y,L,z)%p
    J[0,:,q:q+U]=L@z%p;J[0,:,2*q+U:]=y@L%p
    for j in range(q):
        c[1+j]=-alpha[j]*(L[:,j,:]@z)%p
        J[1+j,:,j]=-(L[:,j,:]@z)%p
        J[1+j,:,2*q+U:]=-alpha[j]*L[:,j,:]%p
        c[1+q+j]=-beta[j]*(L[:,:,j]@y)%p
        J[1+q+j,:,q+U+j]=-(L[:,:,j]@y)%p
        J[1+q+j,:,q:q+U]=-beta[j]*L[:,:,j]%p
    return c,J%p

def sample_jac(c,J,S,T,p):
    W=np.column_stack((np.ones(S.shape[1],np.int64),S.T,T.T))
    val=W@c%p;der=np.einsum('hi,iaj->haj',W,J)%p
    return (val[:,0,None]*der[:,1]-val[:,1,None]*der[:,0])%p

def row_pencils(B,C,h,p,m):
    q,n,U=B.shape;V=C.shape[2]
    pred=(h-1)%m if h<m else m+(h-m-1)%(n-m)
    cols=[np.outer(B[j,k]-B[j,h],C[j,k]-C[j,h]).ravel() for j in range(q) for k in range(n) if k!=h]
    cols += [np.outer(B[j,pred]-B[j,h],C[k,pred]-C[k,h]).ravel() for j in range(q) for k in range(q) if j!=k]
    return null(np.array(cols),p).reshape(-1,U,V)

def eval_pencil(L,B,C,y,z,alpha,beta,p):
    yh=(y-alpha@B)%p;zh=(z-beta@C)%p
    val=np.einsum('i,aij,j->a',yh,L,zh)%p
    D=np.column_stack((-(L@zh)@B.T,L@zh,-(yh@L)@C.T,yh@L))%p
    if len(L)==2:
        v=(val[0]*D[1]-val[1]*D[0])%p
        assert v@np.r_[alpha,y,np.zeros(len(beta)+len(z),np.int64)]%p==0
        assert v@np.r_[np.zeros(len(alpha)+len(y),np.int64),beta,z]%p==0
        return val,v
    return val,None

def test(q,U,V,m,a,b,n,p,rng,literal=False):
    L,S,T,B,C,tries=groups(q,U,V,m,a,b,n,p,rng)
    # Generic full mark, nonzero group components. y,z include all residual coordinates.
    alpha=rng.integers(1,p,q);beta=rng.integers(1,p,q)
    y=rng.integers(0,p,U);z=rng.integers(0,p,V)
    c,J=coeff_and_jac(L,y,z,alpha,beta,p)
    R=2*q+1+min(q,a-1)+min(q,b-1);goal=min(m,R)
    assert rank(c,p)==2
    assert rank(J.reshape(-1,J.shape[2]),p)==R+1
    M=sample_jac(c,J,S,T,p);assert rank(M,p)==goal
    # Independent graph projection derivative: explicit each row.
    Bs=np.zeros((q,U),np.int64);Cs=np.zeros((q,V),np.int64)
    for h in range(m):
        Bs[:,:q]=np.diag(S[:,h]);Cs[:,:q]=np.diag(T[:,h])
        val,v=eval_pencil(L,Bs,Cs,y,z,alpha,beta,p)
        assert np.array_equal(v,M[h])
    actual=[];bad=0
    for h in range(m):
        K=row_pencils(B,C,h,p,m)
        if len(K)!=2: bad+=1;continue
        val,v=eval_pencil(K,B[:,h],C[:,h],y,z,alpha,beta,p)
        if not np.any(val):bad+=1;continue
        actual.append(v)
    assert bad==0 and rank(np.array(actual),p)>=goal
    lit=None
    if literal:
        # Use the same true full mark, supported on cluster, and genuine group bases.
        # Independent literal Jacobian witness can be higher than the regularized cap.
        perm=list(range(1,m))+[0]+(list(range(m+1,n))+[m] if n>m else [])
        P=np.eye(n,dtype=np.int64)[:,perm];eye=np.eye(n,dtype=np.int64)
        X=[];Y=[];Z=[]
        for j in range(q):
            Tj=(eye+2*j*P)%p
            assert rank(Tj,p)==n
            for h in range(n):
                X.append(Tj[:,h]);Y.append(np.r_[np.eye(q,dtype=np.int64)[j],B[j,h]]);Z.append(np.r_[np.eye(q,dtype=np.int64)[j],C[j,h]])
        X.append(np.r_[np.ones(m,np.int64),np.zeros(n-m,np.int64)]);Y.append(np.r_[alpha,y]);Z.append(np.r_[beta,z])
        lit=rank(rref_jac(np.array(X),np.array(Y),np.array(Z),p),p)
        assert lit>=n*(U+q)*(V+q)-n+goal
    return R,goal,rank(np.array(actual),p),tries,lit

def cases():
    out=[]
    for q in range(2,6):
      for U in range(q+1,q+9):
       for V in range(U,q+13):
        nn,rem=divmod(U*V-q*q-2,q)
        if rem:continue
        n=nn+2
        if not (5<=n<=40):continue
        for m in range(2,min(n-2,U+V-2*q-1)+1):
         for a in range(1,U-q+1):
          b=U+V-2*q-m+2-a
          if 1<=b<=V-q:out.append((q,U,V,m,a,b,n))
    return out

def main():
    rng=np.random.default_rng(2026120611)
    cc=cases(); chosen=[cc[i] for i in np.linspace(0,len(cc)-1,30,dtype=int)]
    # Include improvement family q=4, n=v=30, u=9, m=13; D=5*26=130.
    # C=23, ellB=1, ellC=11; choose ellC=C-m+1.
    for q in (3,4,5):
        n=2*q*q-q+2;U=q+1;V=n-q;m=min(3*q+1, (U+V-2*q+2*q+1)//2)
        a=1;b=U+V-2*q-m+1
        if b>=2 and n-m>=2:chosen.append((q,U,V,m,a,b,n))
    # Known small literal examples, all d=1.
    chosen += [(2,3,6,3,1,3,8),(2,3,8,5,1,3,11)]
    chosen=list(dict.fromkeys(chosen))
    for p in (10007,10009):
        cnt=improve=full=0;retries=0
        for case in chosen:
            for attempt in range(4):
                try:
                    R,G,A,P,L=test(*case,p,rng,literal=(case in chosen[-2:]));break
                except AssertionError as e:
                    print('RETRY',p,case,str(e),flush=True);retries+=1
            else:raise AssertionError(('persistent',case,p))
            cnt+=1;improve+=G>min(case[3],2*case[0]+1);full+=G==case[3]
            print('CASE',p,case,'coeff_projective',R,'sample_rank',G,'finite_regularized',A,'probe_trials',P,'literal',L,flush=True)
        print('SUMMARY',p,'cases',cnt,'improved_common_limit',improve,'full_cluster',full,'retries',retries,flush=True)
if __name__=='__main__':main()
