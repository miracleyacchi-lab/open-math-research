#!/usr/bin/env python3
"""Exact small-leaf capacity certificates. No floating point or probable primality.
See README.md for mathematical scope; not a search for actual H2 solutions.
"""
import argparse, json, math, functools, sys
from fractions import Fraction as Q
sys.set_int_max_str_digits(0)

@functools.lru_cache(None)
def prime(n):
    if n<2: return False
    if n%2==0: return n==2
    for d in range(3, math.isqrt(n)+1, 2):
        if n%d==0: return False
    return True

def ceil(x): return -(-x.numerator//x.denominator)
def ceil_log(n,b):
    j=0; t=1
    while t<n:t*=b;j+=1
    return j

def eps(m):return Q(4*(m+1)**2+8,2**m)

@functools.lru_cache(None)
def leaves(m):
    lim=2**m; out=[]; t=0; v=1
    while 2*v<=lim:
        h=1; n=2*v
        while n<=lim:
            l=n-1
            if l!=5 and prime(l):out.append((h,t,l))
            n*=2;h+=1
        v*=5;t+=1
    return tuple(sorted(out))

def capacity_formula(w,p):
    # A deliberately relaxed grid count; the prime count below is stronger.
    m=3*w+12 if p==5 else 2*w+10
    return (m+1)**2//4

def rows(p,b,W):
    n=d=1; lam=Q(1); m=0; data=[]; records=[]
    for w in range(1,W+1):
        n*=p
        while d*b<=n:d*=b
        t=Q(n,d)
        assert 1<t<b
        gap=min(t-1,1-t/b)
        if gap<lam:
            lam=gap; records.append({'w':w,'gap':str(lam)})
        while eps(m)>=lam/2:m+=1
        L=leaves(m)
        assert (len(L)<=((m+1)**2//4))
        if p==5:
            general=sum(t<=w for h,t,l in L)
            odd=sum(t<=w and l!=3 for h,t,l in L)
            # Generic product bound t*lam/2 < 1; odd-e bound <1/2.
            general=min(general,ceil(2/lam)-1)
            odd=min(odd,ceil(1/lam)-1)
        else:
            general=sum(h<=w for h,t,l in L)
            general=min(general,ceil(2/lam)-1)
            odd=None
        minx=ceil(4/lam)
        data.append(dict(w=w,m=m,minx=minx,general=general,odd=odd))
    return data,records

def oddprimes(k):
    out=[];p=3
    while len(out)<k:
        if prime(p):out.append(p)
        p+=2
    return out

def bound_for(k,r,source,base,zero,grid):
    g=math.prod(oddprimes(k)[-r:]); N=2**(k-r)
    if source=='five':
        baseline=2**r*N; first=2**r; col='general'
    else:
        baseline=max(0,N-zero);first=1;col='odd' if source=='odd_binary' else 'general'
    ans=baseline
    for row in grid[first-1:]:
        if g>=ceil_log(row['minx'],base):
            ans+=max(0,N-zero-row[col])
    return dict(k=k,r=r,g_min=g,groups=N,zero_allowance=zero,lower=ans)

def best(k,source,base,zero,grid):
    return max((bound_for(k,r,source,base,zero,grid) for r in range(1,k)),key=lambda row:(row['lower'],-row['r']))

def pure_power(q,m,source,grid):
    # Binary odd-e: only negative packets with c=q^j>1, c=1 mod3 (j=1..m-1).
    # Five: all d=q^j, j=1..m, with c=q^(j-1).
    if source=='odd_binary':
        assert q>3 and prime(q);base=4
        inds=[j for j in range(1,m) if pow(q,j,3)==1]
        col='odd'
    else:
        assert q>=3 and prime(q);base=5
        inds=list(range(m));col='general'
    E0=len(inds);lower=E0
    # compare q^j to the small ceil_log threshold, never form huge powers.
    for row in grid:
        threshold=ceil_log(row['minx'],base)
        j0=ceil_log(threshold,q)
        import bisect
        eligible=E0-bisect.bisect_left(inds,j0)
        lower+=max(0,eligible-row[col])
    return dict(q=q,m=m,source=source,eligible=E0,lower=lower)

def self_test():
    count=0
    for p in (2,5):
        for w in range(1,501):
            m=3*w+12 if p==5 else 2*w+10
            assert (4*(m+1)**2+8)*2*p**w<2**m
            assert capacity_formula(w,p)<=64*w*w
            count+=1
    # Check the integer inequalities behind the induction and Matveev constant.
    # 1.4*30^5*2^(9/2)*2 < 2e9, using sqrt(2)<3/2.
    assert 14*30**5*16*3*2<10*2_000_000_000*2
    for s in range(1,501):
        m=2*s+16
        assert 2*(4*(m+1)**2+8)<2**(s+16)
        assert (m+1)**2//4<=(s+9)**2
        count+=1
    # Multi-prime grouping identity on exact small values using the Mobius product.
    def divs(n):return [d for d in range(1,n+1) if n%d==0]
    def mu(n):
        r=1;p=2
        while p*p<=n:
            if n%p==0:
                n//=p;r=-r
                if n%p==0:return 0
            p+=1
        return -r if n>1 else r
    def cyclo(B,d):
        r=Q(1)
        for l in divs(d):r*=Q(B**l+1)**mu(d//l)
        assert r.denominator==1
        return r.numerator
    grouped=0
    for B in (2,4,5,25):
        for g,d in ((3,1),(5,3),(15,7),(9,5),(21,5),(15,49),(25,9)):
            assert math.gcd(g,d)==1
            v=math.prod(cyclo(B,d*c) for c in divs(g))
            assert v==cyclo(B**g,d)
            # normalized range independent of d
            phi=sum(math.gcd(j,d)==1 for j in range(1,d+1));rad=math.prod(p for p in divs(d) if prime(p))
            x=B**(g*d//rad);R=Q(v,B**(g*phi))
            assert 1-Q(1,x)<R<Q(x,x-1)
            grouped+=1
    # The unconditional zero-cost exception count for base 2.
    assert 10**7>2*9**7
    return {'integer_regressions':count,'grouped_identities':grouped}

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--max-w',type=int,default=4096);ap.add_argument('--max-k',type=int,default=20);args=ap.parse_args()
    assert 1<=args.max_w<=4096 and 2<=args.max_k<=32
    tests=self_test();gb,rb=rows(5,2,args.max_w);gf,rf=rows(2,5,args.max_w)
    tables=[]
    for k in range(2,args.max_k+1):
        tables.append({'k':k,'odd_binary':best(k,'odd_binary',4,0,gb),'all_binary':best(k,'binary',2,6,gb),'five':best(k,'five',5,0,gf)})
    pp=[pure_power(q,m,s,g) for q in (7,13) for m in (10,100,1000,10000) for s,g in (('odd_binary',gb),('five',gf))]
    result={'status':'EXACT_LEAF_PACKING_ACCEPTED','max_w':args.max_w,'max_k':args.max_k,'self_test':tests,'binary_grid':gb,'five_grid':gf,'binary_records':rb,'five_records':rf,'tables':tables,'prime_powers':pp,'max_cutoff':{'binary':max(r['m'] for r in gb),'five':max(r['m'] for r in gf)}}
    print(json.dumps(result,sort_keys=True,indent=2))
if __name__=='__main__':main()
