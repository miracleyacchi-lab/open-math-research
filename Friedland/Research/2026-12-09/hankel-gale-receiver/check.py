"""Exact modular controls for the Hankel/Gale block theorem; no float ranks."""
import numpy as np
from math import isqrt
from itertools import permutations

# Independent implementations: vectorized elimination and scalar elimination.
def rank(M,P):
    M=np.array(M,dtype=np.int64,copy=True)%P
    if M.shape[0]>M.shape[1]: M=M.T.copy()
    k=0
    for j in range(M.shape[1]):
        ix=np.flatnonzero(M[k:,j])
        if not len(ix): continue
        i=k+ix[0]; M[[k,i]]=M[[i,k]]
        M[k]=M[k]*pow(int(M[k,j]),-1,P)%P
        M[k+1:]=(M[k+1:]-M[k+1:,j,None]*M[k])%P
        k+=1
        if k==M.shape[0]: break
    return k

def scalar_rank(M,P):
    M=[[int(x)%P for x in row] for row in M]; k=0
    for j in range(len(M[0])):
        i=next((i for i in range(k,len(M)) if M[i][j]),None)
        if i is None: continue
        M[k],M[i]=M[i],M[k]; inv=pow(M[k][j],-1,P)
        M[k]=[x*inv%P for x in M[k]]
        for i in range(k+1,len(M)):
            if M[i][j]:
                v=M[i][j]; M[i]=[(x-v*y)%P for x,y in zip(M[i],M[k])]
        k+=1
        if k==len(M):break
    return k

def poly(roots,P):
    v=np.array([1],dtype=np.int64)
    for x in roots:v=np.convolve(v,[-x,1])%P
    return v

def radial(a,t,p,P):
    h=a-1-p; L=a+t-1
    assert 0<=p<=a-2 and t>=1
    base=list(range(1,L-h+1)); extra=list(range(L-h+1,L+1))
    choices=[base+[x for x in extra if x!=z] for z in extra]
    R=choices[0]; S,T=R[:a-1],R[a-1:]; pairs=[(S,T)]
    for u in S:
        for v in T:pairs.append(([x for x in S if x!=u]+[v],[x for x in T if x!=v]+[u]))
    pairs += [(R[:a-1],R[a-1:]) for R in choices[1:]]
    X=np.array([poly(S,P) for S,T in pairs]);Y=np.array([poly(T,P) for S,T in pairs]);n=(a-1)*t-p
    assert len(X)==n
    R=np.array([np.outer(x,y).ravel() for x,y in zip(X,Y)])
    assert rank(R,P)==n
    return X,Y

def local(a,t,p,k,h,m,P):
    # m own labels of this B block; n=k+h total full labels.
    X,Y=radial(a,t,p,P); n=k+h; nj=len(X)
    assert 0<=m<=min(n,nj) and p*(n-m)<=h*(t+p)
    roots0=list(range(100,100+a-1-p)); roots1=list(range(200,200+t+p))
    outside=[]
    for j in range(n-m):
        outside.append(poly(roots0+[roots1[(j*p+i)%(t+p)] for i in range(p)],P))
    tau=list(range(1,n+1)); weights=[]
    for u in tau:
        v=1
        for w in tau:
            if w!=u:v=v*(u-w)%P
        weights.append(pow(v,-1,P))
    Z=np.array([[weights[i]*pow(u,j,P)%P for j in range(k)] for i,u in enumerate(tau)])
    V=np.array([[pow(u,j,P) for j in range(h)] for u in tau],dtype=np.int64).reshape(n,h)
    assert rank(Z,P)==k and not np.any(Z.T@V%P)
    E=np.eye(k,dtype=np.int64);A=np.eye(a,dtype=np.int64);B=np.eye(t,dtype=np.int64)
    M=[]
    def arm(x,y,z):return np.einsum('i,j,k->ijk',x,y,z).ravel()
    for x,y in zip(X,Y):
        M.extend(arm(x,y,z) for z in E)
    for i in range(m):
        M.extend(arm(x,Y[i],Z[i]) for x in A)
        M.extend(arm(X[i],y,Z[i]) for y in B)
    for j,x in enumerate(outside):M.extend(arm(x,y,Z[m+j]) for y in B)
    ans=rank(M,P); assert ans==a*t*k,(a,t,p,k,h,m,P,ans,a*t*k)
    if a*t*k<=100:assert scalar_rank(M,P)==ans
    return ans

def plan(a,b,c,r):
    p=(a-1)*b-r;q=r-c
    if p<0 or q<0 or p>(a-2)*b:return None
    # Exact maximum admissible deficit for a block of width t; then unbounded knapsack by width.
    caps=[0]+[min(a-2, ((a-1)*t-c+isqrt((c-(a-1)*t)**2+4*q*t))//2) for t in range(1,b+1)]
    D=[0]*(b+1); prev=[0]*(b+1)
    for i in range(1,b+1):
        D[i],prev[i]=max((D[i-t]+caps[t],t) for t in range(1,i+1))
    if D[b]<p:return None
    out=[];i=b
    while i:
        t=prev[i];d=min(p,caps[t]);out.append((t,d));p-=d;i-=t
    assert p==0 and sum(t for t,d in out)==b and sum((a-1)*t-d for t,d in out)==r
    assert all(d*(c+d)<=t*(q+(a-1)*d) for t,d in out)
    return out

def full(a,b,c,blocks,P,X,Y,Z):
    A=np.eye(a,dtype=np.int64);B=np.eye(b,dtype=np.int64);C=np.eye(c,dtype=np.int64); M=[]
    def arm(x,y,z):return np.einsum('i,j,k->ijk',x,y,z).ravel()
    for x,y,z in zip(X,Y,Z):
        M.extend(arm(u,y,z) for u in A);M.extend(arm(x,v,z) for v in B);M.extend(arm(x,y,w) for w in C)
    return rank(M,P)

def main():
    # Partial blocks with exact factor-swap basis and independent Gale receivers.
    cases=[(3,2,1,3,1,1),(3,4,1,5,2,1),(3,6,1,7,2,0),(4,2,2,4,2,2),(4,5,2,6,3,0),(5,4,3,6,3,2),(5,5,2,7,3,1),(6,4,4,5,4,1),(7,3,0,5,0,0),(7,5,5,7,5,2),(8,4,3,6,4,0)]
    tested=0
    for case in cases:
        a,t,p,k,h,m=case
        if p*(k+h-m)>h*(t+p) or m>(a-1)*t-p: print('not a gate',case);continue
        for P in (1009,1013):print('local',case,P,local(*case,P),flush=True);tested+=1
    print('local controls',tested)
    # Actual unrestricted factors with B-block support, identical integer tuples at both primes.
    forms=[(3,5,7),(3,8,13),(4,5,7),(4,5,9),(4,6,11),(5,5,8),(5,6,7),(5,6,12),(5,6,14),(6,6,15),(7,8,13)]
    rng=np.random.default_rng(20261209);success=fail=0
    for A,b,c in forms:
        r=(A*b*c+A+b+c-3)//(A+b+c-2)
        found=next(((a,B,C,g) for a,B,C in permutations((A,b,c)) if (g:=plan(a,B,C,r)) is not None),None)
        if not found: print('no full gate',A,b,c);continue
        a,B,C,g=found;X=rng.integers(0,1000,(r,a),dtype=np.int64);Z=rng.integers(0,1000,(r,C),dtype=np.int64);Y=np.zeros((r,B),dtype=np.int64)
        i=j=0
        for t,d in g:
            n=(a-1)*t-d;Y[i:i+n,j:j+t]=rng.integers(0,1000,(n,t),dtype=np.int64);i+=n;j+=t
        for P in (1009,1013):
            R=full(a,B,C,g,P,X,Y,Z); print('full',A,b,c,'order',(a,B,C),'blocks',g,P,R,'/',A*b*c,flush=True)
            if R==A*b*c:success+=1
            else:fail+=1
    print('full successes/failures',success,fail)
    for A in range(3,9):
        yes=total=extra=0
        for b in range(max(A,5),25):
            for c in range(b+1,(A-1)*(b-1)):
                r=(A*b*c+A+b+c-3)//(A+b+c-2)
                good=any(plan(a,B,C,r) is not None for a,B,C in permutations((A,b,c)))
                # Compare ONLY previous one-block forest inequality in the two long-axis orders.
                old=any(0<=(a-1)*B-r<=B and r>=C and ((a-1)*B==r or (r-C+a-1)*(B//((a-1)*B-r))>=C+1) for a,B,C in [(A,b,c),(A,c,b)])
                yes+=good;total+=1;extra+=good and not old
        print('gate scan',A,yes,total,'extra over previous one-block inequality',extra,flush=True)
if __name__=='__main__':main()
