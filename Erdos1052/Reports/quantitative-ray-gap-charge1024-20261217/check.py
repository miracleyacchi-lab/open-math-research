from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
@lru_cache(None)
def isprime(n):
    if n<2:return False
    if n%2==0:return n==2
    return all(n%d for d in range(3,isqrt(n)+1,2))

def multipliers(K,w):
    p5=1
    for v in range(w+1):
        k=2*p5
        while k<=K:
            yield k,v
            k*=2
        p5*=5

def leaves(K,w):
    for d,v in multipliers(K+1,w):
        p=d-1
        if p>=3 and p!=5 and isprime(p):yield p,v

# Upper bound on all extensions of prefix P ending at x is P*x/(x-1).
# Return rigorous gap around target R from all finite chains of charge <=W.
# R must not equal a finite prefix (even denominator suffices).
@lru_cache(None)
def gap(R,W):
    assert R>1 and R.denominator%2==0
    b=(2/(R-1))
    cut=2+2*(b.numerator//b.denominator+1)
    best=min(R-1,R-F(cut+1,cut-1)); count=0
    def go(x,P,w,seen):
        nonlocal best,count
        count+=1
        assert P!=R
        if P>R:best=min(best,P-R);return
        best=min(best,R-P)
        U=P*x/(x-1)
        if U<R:best=min(best,R-U);return
        z=2*R/(x*(R-P))
        K=z.numerator//z.denominator
        # If k>K, even the extension cap is strictly less than R.
        k0=max(2,K+1)
        U=P*k0*x/(k0*x-2)
        assert U<R
        best=min(best,R-U)
        for k,v in multipliers(K,W-w):
            y=k*x-1
            if y!=5 and y not in seen and isprime(y):go(y,P*F(y+1,y),w+v,seen|{y})
    for x,w in leaves(cut,W):go(x,F(x+1,x),w,{x})
    assert best>0
    return best,count

# Independently determine exact charge of the one-leaf closure of integer Q.
def closure(Q):
    x=Q; charge=0; path=[]
    while True:
        if x==5 or not isprime(x):return None
        path.append(x); u=x+1
        while u%2==0:u//=2
        while u%5==0:u//=5;charge+=1
        if u==1:return charge,path
        x=u

def scan(W):
    results=[]
    for w in range(1,W+1):
        v=F(5**w)
        while v>=2:v/=2
        vs=[v]
        if v/2>F(2,3):vs.append(v/2)
        tests=0; max_m=0; max_t=0; nodes=0; found=[]
        for V in vs:
            # Global chain cap (32/21), proved in text.
            if V>=F(32,21):continue
            if V>1:
                d,n=gap(V,w); nodes+=n
                M=1
                while V/F(2**M)>=d:M+=1
            else:
                M=1
                while V*(1+F(1,2**M))>1:M+=1
            max_m=max(max_m,M-1)
            for m in range(1,M):
                R=V*(1+F(1,2**m))
                if R<=1:continue
                if V*(1+F(1,2**m))/(1+F(1,2**(3*m)))>=F(32,21):continue
                d,n=gap(R,w);nodes+=n
                T=3
                while R/F(2**(m*T))>=d:T+=2
                max_t=max(max_t,T-2)
                for t in range(3,T,2):
                    if t%5==0:continue
                    # exact ratio and exact candidate root; one leaf iff closure is a path
                    Q=(2**(m*t)+1)//(2**m+1)
                    tests+=1
                    ans=closure(Q)
                    if ans is not None and ans[0]==w:found.append((m,t,ans[1]))
        results.append((w,max_m,max_t,tests,nodes,found))
        print(results[-1],flush=True)
    return results
if __name__=='__main__':
    import sys
    scan(int(sys.argv[1]) if len(sys.argv)>1 else 8)
