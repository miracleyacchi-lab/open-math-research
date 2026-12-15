"""Exact finite-field regression of missing-grid theorem; no computational assumption in proof."""
import numpy as np
P=1000003
rng=np.random.default_rng(20261215)
def rref(M):
    M=np.array(M,dtype=np.int64,copy=True)%P
    h,w=M.shape; piv=[]; r=0
    for c in range(w):
        if r==h: break
        ii=np.flatnonzero(M[r:,c])
        if not len(ii): continue
        i=r+ii[0]; M[[r,i]]=M[[i,r]]
        M[r]=M[r]*pow(int(M[r,c]),-1,P)%P
        coeff=M[:,c].copy();coeff[r]=0
        M=(M-coeff[:,None]*M[r])%P
        piv.append(c);r+=1
    return M,piv
def rank(M):return len(rref(M)[1])
def null(M):
    R,piv=rref(M); w=R.shape[1]; free=[i for i in range(w) if i not in piv]
    B=np.zeros((len(free),w),dtype=np.int64)
    for k,j in enumerate(free):
        B[k,j]=1; B[k,piv]=-R[:len(piv),j]%P
    return B

def conormal(X,Z,ids,p):
    n,a=X.shape;_,b=Z.shape; U=null(np.einsum('ni,nj->nij',X,Z).reshape(n,a*b)); E=a*b-n
    assert len(U)==E
    F=U.reshape(E,a,b); V=[]
    for i in ids:
        C=np.concatenate([np.einsum('i,kij->jk',X[i],F),np.einsum('j,kij->ik',Z[i],F)],axis=0)%P
        B=null(C);assert len(B)==p,(a,b,i,len(B),p)
        V.append(B)
    return U,V


from math import gcd

def params(a,b,p):
    E=a+b-2+p; K,r=divmod(E,p);u=(K+p)//(p+1);v=K-u;M=b-p
    assert r and 2<=K<=M and u<=v<=p*u and v>=a-1 and M>=(p+1)*u+r
    return E,K,r,u,v,M

def check(a,b,p,m,q):
    E,K,r,u,v,M=params(a,b,p); assert m<=a-2 and 1<=q<=(m*r+p-1)//p
    l=a-1; t=m; na=M-p*u-r
    cols=list(range(u))+list(range(na,na+v))
    alpha=rng.integers(1,P,(l,b-1));gamma=rng.integers(1,P,(M,p-1));bt=rng.integers(1,P,M)
    X=[];Z=[];groups=[[] for _ in range(m)]; receivers=[]
    for i in range(l):
        for j in range(b-1):
            if i==t and j>=M: continue
            x=np.zeros(a,dtype=np.int64);z=np.zeros(b,dtype=np.int64)
            x[i]=1;x[-1]=alpha[i,j];z[j]=1;z[-1]=i+1
            if i==t:z[-1]=bt[j];z[M:b-1]=gamma[j]
            if i<m and na<=j<M:x[t]=i+1
            if i<m and j in cols:groups[i].append(len(X))
            if i==t and j<q:receivers.append(len(X))
            X.append(x);Z.append(z)
    U,V=conormal(np.array(X),np.array(Z),sum(groups,[])+receivers,p)
    H=[null(np.concatenate(V[i*K:(i+1)*K])) for i in range(m)]
    assert all(len(z)==r for z in H)
    R=V[m*K:]; coeff=rng.integers(1,P,(q,m))
    F=np.block([[coeff[j,i]*(R[j]@H[i].T%P)%P for i in range(m)] for j in range(q)])
    actual=rank(F);expected=min(m*r,p*q);assert actual==expected,(a,b,p,m,q,actual,expected)
    print(f'actual grid {a}x{b} p={p} E={E} K={K} remainder={r} donors={m} receivers={q}: {actual}/{expected}',flush=True)

if __name__=="__main__":
    for a,b,p in [(4,9,2),(5,13,3),(5,14,3),(6,21,4),(6,22,4),(6,23,4),(7,31,5),(7,32,5),(7,33,5),(7,34,5),(8,44,6),(8,45,6)]:
        E,K,r,u,v,M=params(a,b,p);m=p//gcd(p,r);q=m*r//p
        check(a,b,p,m,q)
        if m>1:check(a,b,p,m-1,((m-1)*r+p-1)//p)

# Reset RNG to the standalone global-check seed.
rng=np.random.default_rng(20261215)

def global_check(a,b,c,p):
    L=a+b-2; E=L+p; n=a*b-E;D=n-c;S=2*c-n;K,r=divmod(E,p);g=K-2;m0=p//gcd(p,r)
    assert n==(a*b*c+L+c-1)//(L+c) and S>D*g and p*S<=D*(L-p)
    X=rng.integers(1,P,(n,a));Z=rng.integers(1,P,(n,b));U,V=conormal(X,Z,list(range(n)),p)
    residual=[]
    for i in range(D):
        Q=null(np.concatenate(V[2*i:2*i+2])); assert len(Q)==L-p
        rec=V[2*D+i*g:2*D+(i+1)*g]
        assert rank(np.concatenate(rec)@Q.T%P)==p*g
        H=null(np.concatenate(V[2*i:2*i+2]+rec));assert len(H)==r
        residual.append(H)
    need=S-D*g;shared=V[2*D+D*g:]; idx=0;recovered=0
    for j in range(0,D,m0):
        H=residual[j:j+m0];m=len(H);q=min(need-idx,m*r//p)
        if q<=0:continue
        coeff=rng.integers(1,P,(q,m))
        M=np.block([[coeff[z,i]*(shared[idx+z]@H[i].T%P)%P for i in range(m)] for z in range(q)])
        assert rank(M)==p*q
        recovered+=p*q;idx+=q
    assert idx==need
    actual=D*E+S*L+D*g*p+recovered
    assert actual==c*E
    print(f'global exact quotient {a}x{b}x{c}: n={n}, p={p}, donors={D}, private={D*g}, shared={need}, rank={actual}/{c*E}',flush=True)

if __name__=='__main__':
    for case in [(4,12,23,4),(5,14,42,3),(5,15,43,4),(5,23,67,6),(5,33,99,8)]:global_check(*case)

from math import gcd
from collections import Counter

def admissible(a,b,p,K):
    M=b-p;u=(K+p)//(p+1);v=K-u
    return 2<=K<=M and u<=v<=p*u and v>=a-1 and M>=(p+1)*u

def new_rule(a,b,p):
    E=a+b-2+p;K,d=divmod(E,p);u=(K+p)//(p+1);v=K-u;M=b-p
    return (d>0 and 2<=p<b and K>=3 and K<=M and u<=v<=p*u and v>=a-1
            and M>=(p+1)*u+d and p//gcd(p,d)<=a-2)

def count(B):
    total=old=new=perfect=0;by_p=Counter();examples=[]
    for a in range(4,B+1):
        for b in range(a,B+1):
            L=a+b-2;ab=a*b;minr=(ab*(b+1)+L+b)//(L+b+1)
            for p in range(2,ab-L-minr+1):
                E=L+p;n=ab-E
                lo=max(b+1,(n-1)*L//(E+1)+1,n//2+1);hi=min((a-1)*(b-1)-1,n*L//E,n-1)
                if lo>hi:continue
                total+=hi-lo+1
                K0=E//p;Kmax=min(K0,(p+1)*((b-p)//(p+1)),b-p)
                g=min(a-2,K0-2)
                if admissible(a,b,p,Kmax):g=max(g,Kmax-2)
                oldhi=min(hi,n*(g+1)//(g+2)) if g>=1 else lo-1
                if p==2 and b>=2*a+8:oldhi=hi
                old+=max(0,oldhi-lo+1)
                if new_rule(a,b,p):
                    added=max(0,hi-max(lo,oldhi+1)+1)
                    if added:
                        by_p[p]+=added;perfect+=int(n*L%E==0 and hi==n*L//E)
                        if p>=3 and len(examples)<15:examples.append((a,b,hi,p,n,n-hi,2*hi-n,K0-2))
                    new+=added
    print(f'B={B}: compared={total}, old={old}, new={old+new}, added={new}, perfect={perfect}, by_p={dict(sorted(by_p.items()))}',flush=True)
    print('examples (a,b,c,p,n,D,S,g):',examples,flush=True)
if __name__=='__main__':
    for B in (50,100):count(B)
