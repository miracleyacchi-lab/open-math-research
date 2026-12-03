"""Independent prime sieve / geometric-series and small-case audit."""
from math import prod, isqrt
from pathlib import Path
from fractions import Fraction
import json

B=2**21+1
sieve=bytearray(b'\1')*(B+1);sieve[:2]=b'\0\0'
for p in range(2,isqrt(B)+1):
    if sieve[p]:sieve[p*p:B+1:p]=b'\0'*((B-p*p)//p+1)
primes=[p for p in range(2,B+1) if sieve[p]]

def factor(n):
    v={}
    for p in primes:
        if p*p>n:break
        while n%p==0:n//=p;v[p]=v.get(p,0)+1
    if n>1:v[n]=v.get(n,0)+1
    return v

def v5(n):
    k=0
    while n%5==0:n//=5;k+=1
    return k

def tmax(b,q):
    if q==5 or (b in (1,2) and q%4==3):return 0
    return 1+v5(q-1)

def signed_nonfive(s,M=None):
    # The sign table is independent of the first implementation's division test.
    sign={1:-1,3:1,5:1,7:-1}[s%8]
    if M is None:
        z=sign*2**((s-1)//2)
        return 2*z*z+2*z+1
    z=sign*pow(2,(s-1)//2,M)%M
    return (2*z*z+2*z+1)%M

def geom(x,q,M):
    r=1
    for i in range(q-1):r=(r*x+(-1 if i%2==0 else 1))%M
    return r

def check_modular():
    n=0
    for b in (1,2,4,8,16,32,2**20):
        for q in primes:
            if q>=2000:break
            if q in (2,5):continue
            k=v5(q-1);M=5**(k+2)
            for j in range(1,5):
                s=q**(j-1)
                if b==2:
                    R=signed_nonfive(s*q,M)*pow(signed_nonfive(s,M),-1,M)%M
                else:R=geom(pow(2,b*s,M),q,M)
                if b in (1,2) and q%4==3:assert R%5 in (2,3)
                else:assert R%5==1 and (R-1)%5**(k+1)==0 and (R-1)%M!=0
                n+=1
    return n

def check_sources(result):
    rows={r['a']:r for r in result['source_rows']};count=0;selected_count=0
    for a in range(1,43):
        N=2**a+1;f=factor(N);assert prod(p**m for p,m in f.items())==N
        roots=sorted(p for p in f if p!=5)
        if any(f[p]!=1 for p in roots):assert a not in rows;continue
        r=rows[a];assert len(roots)==r['root_count'];count+=1
        P={p:factor(p+1) for p in roots}
        ds={p:prod(q**m for q,m in P[p].items() if q not in (2,5)) for p in roots}
        t={p:P[p].get(5,0) for p in roots}
        assert prod(ds.values())==r['D']
        children=[(q,m) for p in roots for q,m in P[p].items() if q not in (2,5)]
        ok=all(m==1 and q not in roots for q,m in children) and len({q for q,m in children})==len(children)
        assert ok==r['direct_unique']
        b=a&-a;u=a//b;expected=[]
        if b>=4:
            ps=[p for p in roots if pow(2,b,p)==p-1]
            p=min(ps,key=lambda p:(t[p],p));expected.append([b,p,ds[p]])
        for q,j in factor(u).items():
            s=q**(j-1)
            if b==2:R=signed_nonfive(s*q)//signed_nonfive(s)
            else:R=(2**(b*s*q)+1)//(2**(b*s)+1)
            # Factor via the already independently factored full source.
            ps=[p for p in roots if R%p==0]
            assert prod(ps)==R
            p=min(ps,key=lambda p:(t[p],p));expected.append([q**j,p,ds[p]])
            assert pow(2,b*q**j,p)==p-1 and pow(2,b*q**(j-1),p)!=p-1
            selected_count+=1
        assert expected==r['selected'] and prod(x[2] for x in expected)==r['D_selected']
    assert count==len(rows) and selected_count==result['selected_prime_power_rows']
    return count,selected_count

def small_sqrt_cases():
    rows=[];checks=0
    # b=1: d=3,11 are excluded structurally by unique supply of 3.
    # d>=13 handled by 2Q<25d. Only d=7 below 13 remains.
    # b=2: d>=13 handled by 4Q<25d, only d=3,7,11 below 13 remain.
    # b>=4: d=3 impossible mod8, d>=7 handled by 4Q<25d.
    for b,ds in [(1,(7,)),(2,(3,7,11))]:
        for d in ds:
            for Q in range(3,13*d if b==1 else 7*d,2):
                f=factor(Q)
                if len(f)!=1:continue
                q,j=next(iter(f.items()))
                if (Q<d*d if b==1 else 2*Q<d*d):continue
                if q==5 or q%4==3:continue # t=0 gives the bound analytically
                checks_here=0
                for h in ((1,2) if b==1 else (1,)):
                    for t in range(tmax(b,q)+1):
                        v=2**(h-1)*d*5**t-1
                        assert v%(b*Q)!=0,(b,d,Q,h,t,v)
                        checks+=1;checks_here+=1
                rows.append({'b':b,'d':d,'Q':Q,'q':q,'j':j,'tmax':tmax(b,q),'checked':checks_here})
    return rows,checks

def concrete_caps():
    # A tighter independent cap for D_selected <= sqrt(a), C=1,
    # if one uses only a<=2 K^k D_selected and distinct chosen child primes.
    ordinary=[p for p in primes if p not in (2,5)]
    caps={}
    for K in (7,13):
        P=1
        for k,p in enumerate(ordinary,1):
            P*=p
            if P>2*K**k and p>K:
                caps[str(K)]={'k_max':k-1,'a_upper':4*K**(2*(k-1)),'first_excluded_k':k,'min_child_product':P}
                break
        else:raise AssertionError
    return caps

if __name__=='__main__':
    r=json.loads(Path(__file__).with_name('verification.json').read_text())
    n=check_modular();assert n==r['modular_valuation_cases']
    ns,nq=check_sources(r)
    rows,nsmall=small_sqrt_cases()
    print(json.dumps({'status':'INDEPENDENT_PACKET_CHILD_CAP_ACCEPTED','modular_valuation_cases':n,'binary_source_rows':ns,'selected_prime_power_rows':nq,'sqrt_small_cases':rows,'sqrt_small_case_checks':nsmall,'sqrt_naive_caps':concrete_caps()},indent=2,sort_keys=True))
