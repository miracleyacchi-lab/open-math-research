"""Fractionally shared donor packets, 2026-12-16 JST.
Standalone scalar scan and genuine pair/jet replay (Python 3, numpy).
This is a consolidated version of the separately executed local scripts;
the local originals and their exact logs are preserved in the run's ZIP.
Pinned prior proof 82044867716e894f84c4400eda96aabc8214f2ee.
Pinned parallel comparison head 8fd6d2671e711e7db4ca0db862ca61460f7b3571.
Local recorded results: first-layer 33333, new gate 11395,
additional vs prior star and Gale 7662 (59 perfect, 7399 long outside half-strip).
940 jet tests, 852 nonempty fixed, 335 Euclid residual, all first samples.
Six specialized and six unrestricted component tests passed.
Full quotient ranks 110,360,720,1260 for (5,5,10),(6,8,20),(8,9,30),(5,18,42).
No finite test is a mathematical dependency.
"""
from math import gcd, comb
from collections import Counter
from functools import lru_cache
from random import Random
import numpy as np

def cd(x,y): return -(-x//y)
def parameters(a,b,c):
    L=a+b-2;r=cd(a*b*c,L+c);E=a*b-r;H=r-c;S=r*L-c*E
    return L,r,E,H,S
def old_star(a,b,c):
    L,r,E,H,S=parameters(a,b,c);d=E-L;A=a-2
    if not 0<d<L-2:return False
    if H>=c:return True
    if H<=0:return False
    t=cd(c-H,H)+2
    if t>r or t*d>E:return False
    if t==2:return 2*d<=E-2
    if t>=4 and d>=A:return True
    if t==3 and d>=2*A:return True
    return (t-1)*d<=b-(1+cd(t-1,a-1))
def old_gale(a,b,c):
    L,r,E,H,S=parameters(a,b,c);D=E-b
    if H<=0 or D<0:return False
    costs=[0]+[max(1,cd(j*(c+j),H+(a-1)*j)) for j in range(1,a-1)]
    dp=[0]+[10**20]*D
    for n in range(1,D+1):
        dp[n]=min(dp[n-j]+costs[j] for j in range(1,min(a-2,n)+1))
    return dp[D]<=b

def outside(A,d,D,m):
    if d==0:return []
    den=D//gcd(D,m)
    if den<=A:
        q,rem=divmod(d,den)
        return [(cd((D+m)*den,D),den)]*q+([(cd((D+m)*rem,D),rem)] if rem else [])
    dp=[0]+[10**20]*d;prev=[0]*(d+1)
    for k in range(1,d+1):
        for j in range(1,min(k,A)+1):
            x=dp[k-j]+cd((D+m)*j,D)
            if x<dp[k]:dp[k]=x;prev[k]=j
    out=[]
    while d:
        j=prev[d];out.append((cd((D+m)*j,D),j));d-=j
    return out

# Tuple B,j,k,v: width, excess, pattern of donor owners, recipient count.
# k=0 no donors; k=1 first; k=2 second; k=3 both.
def component(a,b,d,D,m):
    A=a-2;L=a+b-2;r=a*b-L-d
    if m<=0 or 2*D+m>r or m*d>D*(L-d):return None
    B0=cd(A+2*D+m,a-1);out=outside(A,d,D,m)
    if B0+sum(B for B,j in out)<=b:
        return [(B0,A,3,m)]+[(B,j,0,0) for B,j in out]
    if d<A:return None
    out=outside(A,d-A,D,m);w=sum(B for B,j in out)
    if w>=b:return None
    for m1 in sorted(range(m+1),key=lambda m1:abs(2*m1-m)):
        m2=m-m1
        B1=max(1,cd(A+D+m1,a-1),cd(A*m2,D))
        B2=max(1,cd(A+D+m2,a-1),cd(A*m1,D))
        if B1+B2+w<=b:
            return [(B1,A,1,m1),(B2,A,2,m2)]+[(B,j,0,0) for B,j in out]
    return None
def audit_plan(a,b,d,D,m,plan):
    A=a-2
    assert sum(B for B,j,k,v in plan)<=b
    assert sum(j for B,j,k,v in plan)==A+d
    assert sum(v for B,j,k,v in plan)==m
    assert sum(k in (1,3) for B,j,k,v in plan)==1
    assert sum(k in (2,3) for B,j,k,v in plan)==1
    for B,j,k,v in plan:
        z=0 if k==0 else 2 if k==3 else 1
        assert 1<=j<=A and B>=1
        assert (a-1)*B-j>=z*D+v
        assert (2*D+m-z*D-v)*j<=D*(B+j)
        assert (2-z)*j<=B+j
        if z*D+v:assert j==A
@lru_cache(None)
def capacity(a,b,d,D):
    L=a+b-2;r=a*b-L-d
    for m in range(min(r-2*D,D*(L-d)//d),0,-1):
        p=component(a,b,d,D,m)
        if p is not None:
            audit_plan(a,b,d,D,m,p);return m
    return 0
def groups(a,b,c,cap=12):
    L,r,E,H,S=parameters(a,b,c);d=E-L
    if not 0<d<L-2 or not 0<H<c:return None
    M=c-H;g=gcd(H,M);D=H//g;m=M//g
    p=component(a,b,d,D,m)
    if p is not None:
        audit_plan(a,b,d,D,m,p);return [(D,m,g)]
    cs=[0]+[capacity(a,b,d,D) for D in range(1,min(cap,H)+1)]
    dp=[0]*(H+1);prev=[0]*(H+1)
    for k in range(1,H+1):
        for D in range(1,min(k,len(cs)-1)+1):
            x=dp[k-D]+cs[D]
            if x>=dp[k]:dp[k]=x;prev[k]=D
    if dp[H]<M:return None
    out=[];k=H;left=M
    while k:
        D=prev[k];m=min(left,cs[D]);out.append((D,m,1));left-=m;k-=D
    assert left==0
    return out

def catalogue(a,b,c):
    L,R,E,H,S=parameters(a,b,c);h=E-L;t=c-L;d=E-b
    lo=max(x for x in range(1,a) if x*(L-x+1)<=E)
    return any((a==4,c<=L,a>=10000,a>=5 and b>=(100*a)**12,
       h<=9,h>=9 and a+b>=h*h-2*h+2,a**3>=700*b*b and a*a>=3120*b,
       E<=lo*L,R%a==0,a%2==0 and R%(a//2)==0,t>0 and c//gcd(R,c)<=4,
       t>0 and E==2*b,t>0 and (2*b>(a*t-1)*(2*a-4+t) or (R==(a*(2*b+t)+3)//4 and b>=3*t+8)),
       a>=200000 and t>0 and b>=100000*(a+t),a>=5 and t>0 and b>=a*(100000*a*a+2*a)**2+1000*a*a+100 and 10**6*a**4*t<=b,
       a>=5 and t>0 and h>=a-2 and E//a>=4*a and b-(a-1)*h>=2,
       a>=5 and t>0 and b>=4*a*a and c>=(a-2)*b+1,a>=5 and t>0 and h>=(a-1)**2 and b-(a-1)*h in (0,1),
       a>=5 and t>0 and b>=max(4*a*a,(a-1)**3+1) and c>=(a-2)*b-1,a>=5 and t>0 and 250*d<=19*b,
       2*E<=3*b))
def scan():
    cnt=Counter();zeros=[]
    for a in range(4,19):
      for b in range(a,33):
       for c in range(b+1,(a-1)*(b-1)):
        L,r,E,H,S=parameters(a,b,c);d=E-L
        if not 0<d<L-2 or not 0<H<c:continue
        cnt['first_layer']+=1
        p=groups(a,b,c)
        if p is None:continue
        cnt['new_condition']+=1
        if old_star(a,b,c) or old_gale(a,b,c):continue
        cnt['additional']+=1
        cnt['long_outside_half']+=c>=L and 2*E>3*b
        cnt['perfect']+=S==0
        if not catalogue(a,b,c):
            cnt['outside_catalogue']+=1
            if S==0:zeros.append((a,b,c))
    print(dict(cnt),'outside perfect',zeros)
    assert cnt['first_layer']==33333 and cnt['new_condition']==11395
    assert cnt['additional']==7662 and cnt['perfect']==59
    assert cnt['outside_catalogue']==5682 and len(zeros)==5

P=1009;rng=Random(2026121602)
def rref(A):
    A=np.array(A,dtype=np.int64,copy=True)%P
    m,n=A.shape;i=0;piv=[]
    for j in range(n):
        nz=np.flatnonzero(A[i:,j])
        if not len(nz):continue
        k=i+int(nz[0]);A[[i,k]]=A[[k,i]]
        A[i]=A[i]*pow(int(A[i,j]),-1,P)%P
        coeff=A[:,j].copy();coeff[i]=0
        A=(A-coeff[:,None]*A[i])%P
        piv.append(j);i+=1
        if i==m:break
    return A,piv
def rank(A):return len(rref(A)[1])
def null(A):
    R,piv=rref(A);n=R.shape[1];free=[j for j in range(n) if j not in piv]
    N=np.zeros((n,len(free)),dtype=np.int64)
    for k,j in enumerate(free):
        N[j,k]=1
        for l,i in enumerate(piv):N[i,k]=-R[l,j]%P
    return N
def vec(n):return np.array([rng.randrange(P) for _ in range(n)],dtype=np.int64)
def jets(e,h,alpha):
    return np.array([[comb(j,k)*pow(alpha,j-k,P)%P if j>=k else 0 for k in range(h)] for j in range(e)],dtype=np.int64)
def jet_test():
    count=Counter()
    for e in range(2,12):
      for h in range(1,e+1):
       q=e//h
       for D in range(1,6):
        for n in sorted({max(1,e*D//h-1),max(1,e*D//h),(e*D+h-1)//h+1}):
         fixed=[]
         for j in range(D):
            fixed += [j]*min(q,rng.randrange(3),max(0,n-len(fixed)))
         target=min(n*h,e*D)
         for attempt in range(4):
            alpha=rng.sample(range(1,P),n)
            gs=[np.eye(D,dtype=np.int64)[:,j] for j in fixed]+[vec(D) for _ in range(n-len(fixed))]
            rr=rank(np.concatenate([np.kron(g[:,None],jets(e,h,x))%P for x,g in zip(alpha,gs)],axis=1))
            count['attempts']+=1
            if rr==target:break
         assert rr==target
         count['cases']+=1
         count['nonempty_fixed']+=bool(fixed)
         count['euclidean_residual']+=bool(e%h and n>q*D)
    print('fixed coefficient jets',dict(count))
def gamma_list(D,m):
    return [np.eye(D,dtype=np.int64)[:,j] for j in range(D) for _ in range(2)]+[vec(D) for _ in range(m)]
def specialized(a,b,c,D,m):
    L,r,E,H,S=parameters(a,b,c);d=E-L
    plan=component(a,b,d,D,m);assert plan is not None
    audit_plan(a,b,d,D,m,plan)
    if sum(B for B,j,k,v in plan)<b:plan=plan+[(b-sum(B for B,j,k,v in plan),0,0,0)]
    t=2*D+m;owner=[None]*t;offset=2*D
    for l,(B,j,k,v) in enumerate(plan):
        for p in range(D):
            if k in (1,3):owner[2*p]=l
            if k in (2,3):owner[2*p+1]=l
        for i in range(offset,offset+v):owner[i]=l
        offset+=v
    assert offset==t and None not in owner
    for l,(B,j,k,v) in enumerate(plan):
        owner.extend([l]*((a-1)*B-j-owner.count(l)))
    assert len(owner)==r
    for attempt in range(4):
        xs=[vec(a) for _ in range(r)];gs=gamma_list(D,m);rr=0;dim=0;ok=True
        for l,(B,j,k,v) in enumerate(plan):
            ids=[i for i in range(r) if owner[i]==l]
            ys={i:vec(B) for i in ids}
            W=null(np.array([np.kron(xs[i],ys[i]) for i in ids],dtype=np.int64).reshape(len(ids),a*B))
            if W.shape[1]!=B+j:ok=False;break
            cols=[]
            for i in range(t):
                X=np.kron(xs[i].reshape(1,a),np.eye(B,dtype=np.int64))
                if owner[i]==l:X=np.vstack((X,np.kron(np.eye(a,dtype=np.int64),ys[i].reshape(1,B))))
                K=null(X@W%P)
                if K.shape[1]!=(0 if owner[i]==l else j):ok=False;break
                if K.shape[1]:cols.append(np.kron(gs[i][:,None],K)%P)
            if not ok:break
            if cols:
                Z=np.concatenate(cols,axis=1);rr+=rank(Z);dim+=Z.shape[1]
        if ok and rr==dim==t*d:break
    assert ok and rr==dim==t*d
    print('specialized PASS',a,b,c,D,m,rr,plan)
def actual(a,b,c,full=False):
    L,r,E,H,S=parameters(a,b,c);d=E-L;plan=groups(a,b,c);assert plan
    components=[(D,m) for D,m,n in plan for _ in range(n)]
    assert sum(D for D,m in components)==H and sum(m for D,m in components)==c-H
    okay=False;rr=-1
    for attempt in range(4):
        xs=[vec(a) for _ in range(r)];ys=[vec(b) for _ in range(r)]
        W=null(np.array([np.kron(x,y) for x,y in zip(xs,ys)]))
        if W.shape[1]!=E:continue
        Ks=[]
        for x,y in zip(xs,ys):
            X=np.kron(x.reshape(1,a),np.eye(b,dtype=np.int64));Y=np.kron(np.eye(a,dtype=np.int64),y.reshape(1,b))
            Ks.append(null(np.vstack((X,Y))@W%P))
        if any(K.shape[1]!=d for K in Ks):continue
        idx=0;slot=0;zs=[None]*r;okay=True;ranks=[]
        for D,m in components:
            gs=gamma_list(D,m);t=2*D+m
            Z=np.concatenate([np.kron(g[:,None],K)%P for g,K in zip(gs,Ks[idx:idx+t])],axis=1)
            rr=rank(Z);ranks.append(rr)
            if rr!=t*d:okay=False;break
            for j in range(D):
                z1=np.eye(c,dtype=np.int64)[:,slot+j].copy();z2=z1.copy()
                for k in range(m):z1[slot+D+k]=gs[2*D+k][j]
                zs[idx+2*j]=z1;zs[idx+2*j+1]=z2
            for k in range(m):zs[idx+2*D+k]=np.eye(c,dtype=np.int64)[:,slot+D+k].copy()
            idx+=t;slot+=D+m
        if not okay:continue
        assert idx==r and slot==c
        if full:
            Rs=[null(K.T) for K in Ks]
            rr=rank(np.concatenate([np.kron(z[:,None],R)%P for z,R in zip(zs,Rs)],axis=1))
            if rr!=E*c:continue
        break
    assert okay and (not full or rr==E*c)
    print('actual pair PASS',a,b,c,ranks,'full quotient',rr if full else 'not tested')
if __name__=='__main__':
    scan();jet_test()
    for a,b,c,D,m in [(5,5,10,2,3),(5,18,42,3,4),(6,21,65,2,3),(8,9,30,3,2),(9,26,110,7,4),(12,14,84,5,2)]:
        specialized(a,b,c,D,m)
    for a,b,c,full in [(5,5,10,True),(6,8,20,True),(8,9,30,True),(5,18,42,True),(6,21,65,False),(9,26,110,False)]:
        actual(a,b,c,full)
