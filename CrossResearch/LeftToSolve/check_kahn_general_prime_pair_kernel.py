"""Exact finite regression for KAHN-GENERAL-PRIME-PAIR-KERNEL-20261217.md.
Python 3 + numpy. These are finite checks, not the general-field proof.
"""
from itertools import combinations_with_replacement, product
from collections import Counter
from random import Random
from math import factorial

def mul_linear(f,a,p):
    g=[0]*(len(f)+1)
    for i,v in enumerate(f):
        g[i]=(g[i]-a*v)%p; g[i+1]=(g[i+1]+v)%p
    return g

def divide_linear(f,a,p):
    g=[0]*(len(f)-1);g[-1]=f[-1]
    for j in range(len(g)-1,0,-1):g[j-1]=(f[j]+a*g[j])%p
    assert (f[0]+a*g[0])%p==0
    return g

def test(a,p):
    G=[1]
    for x in a:
        G=mul_linear(mul_linear(G,x,p),x,p)
    distinct=sorted(set(a)); D={x:divide_linear(G,x,p) for x in distinct}
    actual=all(divide_linear(D[x],y,p)[p-1]==0 for x,y in combinations_with_replacement(distinct,2))
    expected=max(Counter(a).values()) >= (p+3)//2
    assert actual==expected,(p,a,actual,expected)

def partitions(n, cap=None):
    if n==0:yield ();return
    for i in range(min(n,cap if cap is not None else n),0,-1):
        for t in partitions(n-i,i):yield (i,)+t

def pair_regression():
    for p in (3,5,7):
        count=0
        for a in combinations_with_replacement(range(p),p):
            test(a,p);count+=1
        print('exhaustive ratio multisets',p,count, 'PASS')
    r=Random(20261217)
    for p in (11,13,17,19,31):
        count=0
        for _ in range(250):
            d=r.randint(1,p)
            vals=r.sample(range(p),d)
            a=[r.choice(vals) for _ in range(p)]
            test(a,p); count+=1
        print('seeded ratio multisets',p,count,'PASS')
    for p in (3,5,7,11,13):
        count=0;k=(p+1)//2
        for n in range(p,p+8):
            for m in partitions(n):
                assert (sum(min(x,k) for x in m)>=p)==(n-max(m)>=(p-1)//2)
                count+=1
        print('extension multiplicity partitions',p,count,'PASS')

def kernel_regression():
    import numpy as np
    def rank(a,p):
        a=a.copy();r=0
        for j in range(a.shape[1]):
            ids=np.flatnonzero(a[r:,j])
            if not len(ids):continue
            i=r+ids[0];a[[r,i]]=a[[i,r]]
            a[r]=(a[r]*pow(int(a[r,j]),-1,p))%p
            a[r+1:]=(a[r+1:]-a[r+1:,j,None]*a[r])%p
            r+=1
            if r==a.shape[0]:break
        return r
    for p in (3,5,7,11):
        count=0
        for s in range(1,7):
            E=[[e for e in product(range(3),repeat=s) if sum(e)==d] for d in range(2*s+1)]
            def mat(d,k):
                if d<0:return np.zeros((len(E[d+k]),0),dtype=np.int64)
                X=np.array(E[d]);Y=np.array(E[d+k]);D=Y[:,None,:]-X[None,:,:]; ok=np.all(D>=0,axis=2); twos=np.sum(D==2,axis=2)
                coeff=np.array([factorial(k)*pow(pow(2,t,p),-1,p)%p for t in range(s+1)])
                return ok*coeff[twos]
            for k in range(1,p):
                for d in range(s+1):
                    if 2*d+k>2*s:continue
                    a=mat(d,k);b=mat(d-p+k,p-k)
                    assert np.all((a@b)%p==0)
                    assert rank(a,p)+rank(b,p)==len(E[d]),(p,s,d,k)
                    count+=1
        print('cube-algebra exact kernel identity',p,count,'PASS')

if __name__=='__main__':
    pair_regression()
    kernel_regression()
