from itertools import combinations,product
from math import factorial
from collections import defaultdict
from random import Random

def rank(A,p):
    A=[list(x) for x in A];r=0
    for j in range(len(A[0])):
        k=next((i for i in range(r,len(A)) if A[i][j]%p),None)
        if k is None:continue
        A[r],A[k]=A[k],A[r];u=pow(A[r][j]%p,-1,p);A[r]=[u*x%p for x in A[r]]
        for i in range(r+1,len(A)):
            c=A[i][j]%p
            if c:A[i]=[(x-c*y)%p for x,y in zip(A[i],A[r])]
        r+=1
        if r==len(A):break
    return r

def inv(A,p):
    n=len(A); a=[list(r)+[int(i==j) for j in range(n)] for i,r in enumerate(A)]
    for j in range(n):
        k=next(i for i in range(j,n) if a[i][j]%p)
        a[j],a[k]=a[k],a[j];u=pow(a[j][j]%p,-1,p);a[j]=[u*x%p for x in a[j]]
        for i in range(n):
            if i!=j:
                c=a[i][j]%p;a[i]=[(x-c*y)%p for x,y in zip(a[i],a[j])]
    return [r[n:] for r in a]

def times(f,l,m,p):
    out=defaultdict(int)
    for e,v in f.items():
        if sum(e)>=m:continue
        for j,a in enumerate(l):
            if a:out[e[:j]+(e[j]+1,)+e[j+1:]]+=a*v
    return {e:v%p for e,v in out.items() if v%p}

def geom(f,l,m,p):
    out=defaultdict(int,f);term=f
    for _ in range(m):
        term=times(term,[-a for a in l],m,p)
        if not term:break
        for e,v in term.items():out[e]+=v
    return {e:v%p for e,v in out.items() if v%p}

def lam(f,m,p):
    fs=[factorial(i)%p for i in range(m+1)];ans=0
    for e,v in f.items():
        if sum(e)!=m:continue
        for a in e:v=v*fs[a]%p
        ans=(ans+v)%p
    return ans

def calc(B,p):
    d=len(B);m=d-2;P={(0,)*d:1}
    for row in B:P=geom(P,row,m,p)
    sigma=lam(P,m,p);D=[];direct=[]
    for b in range(d):
        R=geom(P,B[b],m,p)
        D.append([(-lam(times(R,[int(k==j) for k in range(d)],m,p),m,p))%p for j in range(d)])
        direct.append([(lam(R,m,p)+lam(times(R,B[a],m,p),m,p))%p for a in range(d)])
    tau=[[ (sigma-sum((B[a][k]-B[b][k])*D[b][k] for k in range(d)))%p for b in range(d)] for a in range(d)]
    assert all(tau[a][b]==direct[b][a] for a in range(d) for b in range(d))
    assert all(sum(row)%p==0 for row in D)
    assert all(sum(D[a][k] for a in range(d))%p==0 for k in range(d))
    M=[[0]+[1]*d]+[[1]+list(r) for r in B];C=inv(M,p)
    stat=all((D[a][k]+sigma*C[k+1][a+1])%p==0 for a in range(d) for k in range(d))
    assert stat==all(tau[a][b]==0 for a in range(d) for b in range(d) if a!=b)
    return sigma,tau,stat

def normalize(V,i,p):
    J=[j for j in range(len(V)) if j!=i]
    return [[V[k][a]*pow(V[k][i]*V[i][a]%p,-1,p)%p for k in J] for a in J]

# Verify the combinatorial normal-span proof on actual matrices via exact enumeration.
def flat_check(V,p):
    n=len(V);count=0
    for i in range(n):
        for s in range(1,n):
            for S0 in combinations(range(n),s):
                S=set(S0)
                for c in (s,s+1):
                    if c>=n:continue
                    for J0 in combinations(range(n),c):
                        J=set(J0);Jc=[j for j in range(n) if j not in J]
                        rr=c+rank([[V[k][a] for a in S0] for k in Jc],p)
                        if rr>=n:continue
                        m=2*(c-s)-int(i in J)+int(i in S)
                        if rr==s:assert m<=-1
                        if rr==s+1 and m>0:
                            # The only possible case is two independent hyperplanes.
                            assert s==c==1,(n,p,i,S,J,rr,m)
                        count+=1
    return count

def main():
    # Earlier example where all sigma_i are nonzero.
    V=[[0,6,1,6,6,5],[2,0,2,2,1,3],[6,5,0,3,3,3],[2,3,4,0,6,2],[3,4,6,2,0,2],[6,6,3,1,4,0]]
    for i in range(6):
        sig,tau,stat=calc(normalize(V,i,7),7)
        vals=[(a,b,tau[a][b]) for a,b in product(range(5),repeat=2) if a!=b and tau[a][b]]
        print('previous example',i,'sigma',sig,'first nonzero ratio',vals[:1],'stationary',stat)
    rng=Random(20261217);tot=0; matrices=0;old=0;new=0;unresolved=0;flatn=0
    for n,p,tests in [(5,5,25),(6,7,25),(8,11,8)]:
        # p=2n-5
        for t in range(tests):
            while True:
                V=[[0 if i==j else rng.randrange(1,p) for j in range(n)] for i in range(n)]
                if rank(V,p)==n:break
            # check all points, not just those needed by the sufficient criterion
            C=[calc(normalize(V,i,p),p) for i in range(n)];tot+=n;matrices+=1
            if any(s==0 for s,_,_ in C):old+=1
            elif any(not z for _,_,z in C):new+=1
            else:unresolved+=1
            if t==0:flatn+=flat_check(V,p)
    print('matrix regression',matrices,'local scalar cases',tot,'old covered',old,'new covered',new,'unresolved',unresolved,'PASS')
    print('normal-span rank cases',flatn,'PASS')
    for n,p in [(5,5),(6,7),(8,11)]:
        V=[[int(i!=j) for j in range(n)] for i in range(n)]
        if rank(V,p)==n:
            s,T,z=calc(normalize(V,0,p),p);print('J-I example',n,p,s,z)
if __name__=='__main__':main()
