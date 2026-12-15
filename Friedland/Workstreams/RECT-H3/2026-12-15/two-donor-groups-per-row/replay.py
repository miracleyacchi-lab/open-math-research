"""Exact finite-field regression for two donor groups on the same grid row.
No finite test is used in the mathematical proof.
"""
import numpy as np
from math import gcd
P=1000003
rng=np.random.default_rng(20261215)
def rref(M):
    M=np.array(M,dtype=np.int64,copy=True)%P
    h,w=M.shape;piv=[];r=0
    for c in range(w):
        if r==h:break
        ii=np.flatnonzero(M[r:,c])
        if not len(ii):continue
        i=r+ii[0];M[[r,i]]=M[[i,r]]
        M[r]=M[r]*pow(int(M[r,c]),-1,P)%P
        coeff=M[:,c].copy();coeff[r]=0
        M=(M-coeff[:,None]*M[r])%P
        piv.append(c);r+=1
    return M,piv
def rank(M):return len(rref(M)[1])
def null(M):
    R,piv=rref(M);w=R.shape[1];free=[i for i in range(w) if i not in piv]
    B=np.zeros((len(free),w),dtype=np.int64)
    for k,j in enumerate(free):B[k,j]=1;B[k,piv]=-R[:len(piv),j]%P
    return B
def conormals(X,Z,ids,p):
    n,a=X.shape;_,b=Z.shape;U=null(np.einsum('ni,nj->nij',X,Z).reshape(n,a*b));E=a*b-n
    assert len(U)==E
    F=U.reshape(E,a,b);V=[]
    for i in ids:
        C=np.concatenate([np.einsum('i,kij->jk',X[i],F),np.einsum('j,kij->ik',Z[i],F)],axis=0)%P
        N=null(C);assert len(N)==p,(a,b,i,len(N),p)
        V.append(N)
    return V

def params(a,b,p):
    E=a+b-2+p;K,d=divmod(E,p);C=a+2*p-2;M=b-p
    assert 0<d<p
    s=K-(C+d+p-1)//p;u1=s//2;u2=s-u1;v1=K-u1;v2=K-u2
    na=p*u2+d;nb=p*u1+d
    assert 1<=u1<=u2<=v2 and v2>=a-1 and na>=u1+v2 and nb>=u2+v1 and na+nb<=M and M-na-nb<p and min(na,nb)>=p
    return E,K,d,M,u1,u2,v1,v2,na,nb

def check(a,b,p,m,q):
    E,K,d,M,u1,u2,v1,v2,na,nb=params(a,b,p)
    assert 1<=m<=min(p,2*(a-2)) and 1<=q<=(m*d+p-1)//p and q<=M
    nr=(m+1)//2;t=nr;l=a-1
    J1=set(range(u1))|set(range(na+u2,na+u2+v1))
    J2=set(range(na,na+u2))|set(range(u1,u1+v2))
    assert len(J1)==len(J2)==K and not J1&J2
    alpha=rng.integers(1,P,(l,b-1));gamma=rng.integers(1,P,(M,p-1));bt=rng.integers(1,P,M)
    X=[];Z=[];groups=[[] for _ in range(m)];receivers=[]
    for i in range(l):
        for j in range(b-1):
            if i==t and j>=M:continue
            x=np.zeros(a,dtype=np.int64);z=np.zeros(b,dtype=np.int64)
            x[i]=1;x[-1]=alpha[i,j];z[j]=1;z[-1]=i+1
            if i==t:z[-1]=bt[j];z[M:b-1]=gamma[j]
            if i<nr:
                x[t]=(i+1)*(0 if j<na else 1 if j<na+nb else 2)
                if j in J1:groups[2*i].append(len(X))
                if 2*i+1<m and j in J2:groups[2*i+1].append(len(X))
            if i==t and j<q:receivers.append(len(X))
            X.append(x);Z.append(z)
    assert all(len(g)==K for g in groups)
    V=conormals(np.array(X),np.array(Z),sum(groups,[])+receivers,p)
    H=[null(np.concatenate(V[i*K:(i+1)*K])) for i in range(m)]
    assert all(len(h)==d for h in H)
    R=V[m*K:];coeff=rng.integers(1,P,(q,m))
    F=np.block([[coeff[j,i]*(R[j]@H[i].T%P)%P for i in range(m)] for j in range(q)])
    actual=rank(F);expected=min(m*d,p*q);assert actual==expected,(a,b,p,m,q,actual,expected)
    print(f'grid {a}x{b} p={p} E={E} K={K} delta={d} donors={m} rows={nr} receivers={q}: {actual}/{expected}',flush=True)

def global_check(a,b,c,p):
    L=a+b-2;E=L+p;n=a*b-E;D=n-c;S=2*c-n;K,d=divmod(E,p);g=K-2;m0=p//gcd(p,d)
    assert n==(a*b*c+L+c-1)//(L+c) and S>D*g and p*S<=D*(L-p)
    X=rng.integers(1,P,(n,a));Z=rng.integers(1,P,(n,b));V=conormals(X,Z,list(range(n)),p)
    residual=[]
    for i in range(D):
        Q=null(np.concatenate(V[2*i:2*i+2]));assert len(Q)==L-p
        rec=V[2*D+i*g:2*D+(i+1)*g]
        assert rank(np.concatenate(rec)@Q.T%P)==p*g
        H=null(np.concatenate(V[2*i:2*i+2]+rec));assert len(H)==d
        residual.append(H)
    need=S-D*g;shared=V[2*D+D*g:];idx=0;recovered=0
    for j in range(0,D,m0):
        H=residual[j:j+m0];m=len(H);q=min(need-idx,m*d//p)
        if q<=0:continue
        coeff=rng.integers(1,P,(q,m))
        M=np.block([[coeff[z,i]*(shared[idx+z]@H[i].T%P)%P for i in range(m)] for z in range(q)])
        assert rank(M)==p*q
        recovered+=p*q;idx+=q
    assert idx==need
    actual=D*E+S*L+D*g*p+recovered;assert actual==c*E
    print(f'global exact quotient {a}x{b}x{c}: n={n}, p={p}, donors={D}, shared={need}, rank={actual}/{c*E}',flush=True)

if __name__=='__main__':
    for a,b,p in [(4,23,3),(4,21,3),(4,15,4),(4,21,4),(4,38,6),(4,50,3),(4,52,8),(5,26,4),(5,28,4),(5,38,4),(5,54,12),(6,42,5),(6,23,5),(6,24,5),(6,55,7),(6,62,10)]:
        E,K,d,*_=params(a,b,p);m=p//gcd(p,d)
        check(a,b,p,m,m*d//p)
        check(a,b,p,m-1,((m-1)*d+p-1)//p)
    for case in [(4,23,57,3),(4,38,92,6),(5,26,85,4),(4,24,52,6),(4,41,107,4)]:global_check(*case)

from collections import Counter

def compare(B):
    count=zero=noncong=0;by_p=Counter();ex=[];first=0
    for a in range(4,B+1):
        for b in range(a,B+1):
            L=a+b-2
            for p in range(3,b):
                E=L+p;K,d=divmod(E,p);C=a+2*p-2;M=b-p;n=a*b-E
                if not d or not a-2 < p//gcd(p,d) <= 2*(a-2):continue
                s=K-(C+d+p-1)//p;u1=s//2;u2=s-u1;v1=K-u1;v2=K-u2
                A=p*u2+d;B0=p*u1+d;w=M-A-B0
                if not(1<=u1<=u2<=v2 and v2>=a-1 and A>=u1+v2 and B0>=u2+v1 and 0<=w<p and min(A,B0)>=p):continue
                lo=max(b+1,(n-1)*L//(E+1)+1,n//2+1)
                hi=min((a-1)*(b-1)-1,n*L//E,n-1)
                if lo>hi:continue
                g=K-2
                lo=max(lo, n*(g+1)//(g+2)+1)
                if lo>hi:continue
                Dmax=n-lo;mmax=a-2
                vals=[j*d//p for j in range(mmax+1)]
                dp=[0]*(Dmax+1)
                for i in range(1,Dmax+1):dp[i]=max(dp[i-j]+vals[j] for j in range(1,min(i,mmax)+1))
                for c in range(lo,hi+1):
                    D=n-c;S=2*c-n;need=S-D*g
                    assert need>0 and p*S<=D*(L-p)
                    if dp[D]>=need:continue
                    count+=1;zero+=int(n*L==c*E);noncong+=int(w>0);by_p[p]+=1
                    if len(ex)<15:ex.append((a,b,c,p,n,K,d,w,D,S,need,dp[D]))
    print(f'axes <= {B}: extra={count}, perfect={zero}, noncongruent={noncong}, p histogram={dict(sorted(by_p.items()))}')
    print('examples (a,b,c,p,n,K,delta,aux,D,S,need,old_capacity):',ex)
if __name__=='__main__':
    for B in [50,100]:compare(B)
