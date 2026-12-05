import json, math, itertools
from fractions import Fraction
from collections import Counter

def prime(n):
    return n >= 2 and all(n%d for d in range(2,math.isqrt(n)+1))
def order(q,p):
    d=1; x=q%p
    while x!=1: x=x*q%p; d+=1
    return d
def subgroup(q,p): return {pow(q,i,p) for i in range(order(q,p))}
def generators(p):
    H={1}; Q=[]
    for q in range(3,p,2):
        if prime(q) and q not in H:
            old=len(H); H={a*b%p for a in H for b in subgroup(q,p)}; Q.append(q)
            assert len(H)>=2*old
        if len(H)==p-1: break
    assert len(H)==p-1 and len(Q)<=(p-1).bit_length()-1
    return Q

def offsets(L): return [0,0]+list(range(1,L)) if L else [0]
def conv(A,B,p):
    C=Counter()
    for a,x in A.items():
        for b,y in B.items(): C[a*b%p]+=x*y
    return C
def tau(n): return sum(1+(i*i!=n) for i in range(1,math.isqrt(n)+1) if n%i==0)
def ceilroot(n,k):
    lo,hi=0,1
    while hi**k<n: hi*=2
    while hi-lo>1:
        m=(lo+hi)//2
        if m**k>=n: hi=m
        else: lo=m
    return hi

def gapM(X):
    v=1; gap=Fraction(1)
    for w in range(1,X+1):
        v*=5; z=v.bit_length()-1
        gap=min(gap,abs(Fraction(v,2**z)-1),abs(Fraction(v,2**(z+1))-1))
    M=7
    while Fraction(16,2**M)>=gap: M+=1
    return M

def table():
    ps=[p for p in range(3,60,2) if prime(p)]; out=[]
    for X in [1,10,30,100,1000,10000]:
        m0=gapM(X); best=None
        for N in range(2,9):
            P=ps[N-1]; M=max(m0,P+1); D=max(2,max(tau(v) for v in range(1,M*M)))
            Z=2*M*(M+1)+1; L=4; v=1
            while v<M: v*=3; L+=1
            bound=max(2*D*Z*L,D*Z*(P-1)**2,D*P**((P-1).bit_length()-1),ceilroot((D*Z)**N,N-1))
            row=(bound,N,M,D)
            if best is None or row<best: best=row
        out.append([X,m0,*best])
    return out

def main():
    checks=Counter()
    for p in range(5,401,2):
        if not prime(p): continue
        Q=generators(p); checks['generator_primes']+=1
        if p>=7:
            assert any(p<3*r<2*p for r in range(1,p,2)); checks['odd_interval']+=1
        for q in Q:
            d=order(q,p)
            for L in range(d,3*d+3):
                C=Counter(pow(q,i,p) for i in offsets(L))
                assert len(C)==d and all(2*d*v>=L+1 for v in C.values()); checks['half_uniform']+=1
        for j in range(5):
            H=Counter({1:1}); T=1
            for q in Q:
                L=p-1+j+(q%7); T*=L+1; H=conv(H,Counter(pow(q,i,p) for i in offsets(L)),p)
            assert sum(H.values())==T and len(H)==p-1 and min(H.values())*2**len(Q)*(p-1)>=T
            checks['convolutions']+=1
    # ell=3 with generator 5, and character-bias offset lists.
    for L in range(2,300):
        C=Counter(pow(5,i,3) for i in offsets(L)); assert min(C.values())*4>=L+1; checks['ell3']+=1
    for L in range(500):
        assert sum((-1)**i for i in offsets(L))>=0; checks['character_bias']+=1
    # Pairing and self-balancing inequalities, synthetic exponent profiles only.
    for r in range(1,5):
        for Ls in itertools.product(range(5),repeat=r):
            G=math.prod(L+1 for L in Ls); Nplus=(G+math.prod(1-L for L in Ls))//2
            for L in Ls:
                if L: assert G//(L+1)<=Nplus; checks['pairing']+=1
    for N in range(2,9):
        for C in range(1,100):
            for v in range(1,15):
                if v**N<=C*v:
                    assert (C*v)**(N-1)<=C**N; checks['self_power']+=1
    print(json.dumps({'checks':dict(checks),'bound_table_columns':['X','gap_M','bound','N','M','D'],'bound_table':table()},sort_keys=True,indent=2))
if __name__=='__main__': main()
