"""Exact finite-field controls for dependent fixed-pivot interpolation.
No rank-dependent resampling. Generic factors are fixed by SHA256.
"""
import hashlib
import numpy as np


def vec(tag,n):
    return np.array([int.from_bytes(hashlib.sha256(f'{tag}/{i}'.encode()).digest()[:4],'big') % 10007 for i in range(n)],dtype=np.int64)


def unit(n,i):
    x=np.zeros(n,dtype=np.int64); x[i]=1; return x


class Echelon:
    def __init__(self,n,p):
        self.n=n; self.p=p; self.basis={}
    def add(self,arr):
        p=self.p; row=arr.copy()%p
        while True:
            nz=np.flatnonzero(row)
            if len(nz)==0: return
            i=int(nz[0])
            if i not in self.basis:
                self.basis[i]=row*pow(int(row[i]),-1,p)%p
                return
            row=(row-row[i]*self.basis[i])%p
    @property
    def rank(self): return len(self.basis)


def check(t,u,v,slopes,prime):
    a,b=t+u,t+v; h=len(slopes)
    assert 1<=v<=h<=min(u,t-2)
    # basis of the conormal after t full own labels at matching coordinates
    ii=[]; jj=[]; ww=[]
    for i in range(a):
        for j in range(b):
            if i<t and j<t: continue
            colors=[(-(i+1),1)] if i<t else ([(-(j+1),1)] if j<t else [(1,0),(0,1)])
            for w in colors: ii.append(i); jj.append(j); ww.append(w)
    ii=np.array(ii); jj=np.array(jj); ww=np.array(ww)
    N=len(ii); assert N==2*a*b-t*(a+b)
    tag=f'{t}/{u}/{v}/{slopes}'
    z=[vec(f'{tag}/z/{l}',b) for l in range(h)]
    y=[unit(a,t+l) for l in range(h)]
    c=[slopes.count(i) for i in range(t)]
    C=h*(u-1)+sum(min(v,h-ci) for ci in c)
    baseline=Echelon(N,prime); mixed=Echelon(N,prime)
    def radial(y,z,M):
        row=y[ii]*z[jj]
        for k in range(2): M.add(row*ww[:,k])
    for l in range(h):
        for M in [baseline,mixed]:radial(y[l],z[l],M)
    for l,j in enumerate(slopes):
        w=ww[:,0]+(j+1)*ww[:,1]
        for row in range(a):mixed.add((ii==row)*z[l][jj]*w)
    # Test all prefixes, including just before saturation and after.
    failures=[]; checks=0
    for step in range(max(0,(N-2*h+1)//2)+2):
        D=max(0,N-2*(h+step)); expected=max(0,D-C)
        checks+=2
        if N-baseline.rank!=D:failures.append(('baseline',step,N-baseline.rank,D))
        if N-mixed.rank!=expected:failures.append(('mixed',step,N-mixed.rank,expected))
        if step>0 and baseline.rank==mixed.rank==N:break
        Y=vec(f'{tag}/Y/{step}',a); Z=vec(f'{tag}/Z/{step}',b)
        radial(Y,Z,baseline); radial(Y,Z,mixed)
    return checks,failures,C


def main():
    profiles=[]
    for t in range(4,10):
        for h in range(2,t-1):
            for v in sorted(set([1,h,max(1,h-1),max(1,h//2)])):
                for slopes in sorted(set([(0,)*h,tuple(i%t for i in range(h)),tuple(i%2 for i in range(h))])):
                    profiles.append((t,h+1,v,slopes))
    # Full exact matrices, same integers for both primes.
    checks=0; fail=0
    for t,u,v,slopes in profiles:
        for prime in (1009,1013):
            n,f,C=check(t,u,v,slopes,prime); checks+=n
            if f:
                fail+=1
                print('FINITE_FIELD_SHORTFALL',t,u,v,slopes,prime,'capacity',C,'first',f[0], 'count',len(f),flush=True)
    print(f'profiles={len(profiles)} prime_profiles={2*len(profiles)} rank_checks={checks} shortfall_profiles={fail}',flush=True)
    # Perfect-format obstruction, integer-only.
    from math import gcd
    for j in range(3,10003):
        a=4*j+3; m=(a-2)*(a-3)//2; p=m//2; L=a+m-2; D=a+2*m-2
        r=a*m*m//D; t,k=divmod(r,p); d=2*a*m-t*L-2*r
        assert r*D==a*m*m and t==a-2 and p*d==k*L
        assert k//gcd(p,k)==a-4 and a-4>(t-1)//2
    print('perfect_budget_checks=10000 PASS')

if __name__=='__main__':main()
