"""Exact regressions for the packet/direct-child bound. Python stdlib only.
Not a proof of the universal theorem; see README.md for that proof.
"""
from math import prod, isqrt, gcd
from functools import lru_cache
from fractions import Fraction
import json

@lru_cache(None)
def factor(n):
    assert n >= 1
    fs=[];d=2
    while d*d<=n:
        if n%d==0:
            e=0
            while n%d==0:n//=d;e+=1
            fs.append((d,e))
        d=3 if d==2 else d+2
    if n>1:fs.append((n,1))
    return tuple(fs)

def val(n,p):
    assert n!=0
    v=0
    while n%p==0:n//=p;v+=1
    return v

def half(s,sign):
    return (1<<s)+sign*(1<<((s+1)//2))+1

def nonfive_half(s):
    a,b=half(s,1),half(s,-1)
    assert (a%5==0)!=(b%5==0)
    return a if a%5 else b

def nonfive_half_mod(s,M):
    a=(pow(2,s,M)+pow(2,(s+1)//2,M)+1)%M
    b=(pow(2,s,M)-pow(2,(s+1)//2,M)+1)%M
    assert (a%5==0)!=(b%5==0)
    return a if a%5 else b

def packet(b,q,j):
    s=q**(j-1)
    if b==2:
        n,d=nonfive_half(s*q),nonfive_half(s)
    else:
        n,d=(1<<(b*s*q))+1,(1<<(b*s))+1
    assert n%d==0 and n//d>1
    return n//d

def packetmod(b,q,j,M):
    s=q**(j-1)
    if b==2:n,d=nonfive_half_mod(s*q,M),nonfive_half_mod(s,M)
    else:n,d=(pow(2,b*s*q,M)+1)%M,(pow(2,b*s,M)+1)%M
    assert gcd(d,M)==1
    return n*pow(d,-1,M)%M

def packet_valuation(b,q,j):
    if q==5:return None
    k=val(q-1,5);M=5**(k+2)
    R=packetmod(b,q,j,M)
    if b in (1,2) and q%4==3:
        assert R%5 in (2,3)
        return 0
    assert R%5==1 and (R-1)%5**(k+1)==0 and (R-1)%M!=0
    return k+1

def labels(p):
    h,t=val(p+1,2),val(p+1,5)
    return h,t,(p+1)//(2**h*5**t)

def main():
    primes=[q for q in range(3,2000,2) if factor(q)==((q,1),)]
    n_mod=0;n_int=0;n_transport=0
    for b in (1,2,4,8,16,32,2**20):
        for q in primes:
            for j in range(1,5):
                tmax=packet_valuation(b,q,j)
                if tmax is not None:n_mod+=1
                if b*q**j<=2400:
                    R=packet(b,q,j);n_int+=1
                    assert ((1<<(b*q**j))+1)%R==0
                    assert R%5!=0
                    if q!=5:
                        if tmax==0:assert R%5 in (2,3)
                        else:assert val(R-1,5)==tmax
                    if b==2:
                        s=q**(j-1);chi=1 if q%8 in (1,7) else -1
                        for sign in (1,-1):
                            assert half(s*q,sign*chi)%half(s,sign)==0
                            n_transport+=1
    n_synth=0
    for b in (1,2,4,8):
        for q in primes:
            if q>307:break
            for j in range(1,4):
                Q=q**j; k=val(q-1,5)
                cap=0 if q==5 or (b in (1,2) and q%4==3) else 1+k
                for h in ((1,2) if b==1 else (1,)):
                    for t in range(cap+1):
                        c=2**(h-1)*5**t
                        if gcd(c,Q)>1:continue
                        for z in range(5):
                            d=pow(c,-1,Q)+z*Q
                            if d<=0 or c*d==1:continue
                            l=(c*d-1)//Q
                            assert l>0 and c*d-1==Q*l
                            if t and k:
                                m=min(t,k)
                                assert l%(5**m)==5**m-1
                            assert Q < (13 if b==1 else 7)*d
                            n_synth+=1
    rows=[];strict=[];n_select=0
    for a in range(1,43):
        source=2**a+1; f=dict(factor(source)); assert prod(p**m for p,m in f.items())==source
        if any(m!=1 for p,m in f.items() if p!=5):continue
        roots=sorted(p for p in f if p!=5)
        data={p:labels(p) for p in roots};sup=[]
        direct_ok=True
        for p,(h,t,d) in data.items():
            assert h<=2 and (a%2==1 or h==1)
            for z,m in factor(d):
                assert z not in (2,5)
                if m!=1 or z in sup or z in roots:direct_ok=False
                sup.append(z)
        b=2**val(a,2);u=a//b
        selections=[]
        if b>=4:
            qs=[p for p in roots if (2**b+1)%p==0];assert qs
            p=min(qs,key=lambda p:(data[p][1],p));h,t,d=data[p]
            assert h==1 and t==0 and (p-1)%(2*b)==0 and d>b
            selections.append((b,p,d))
        for q,j in factor(u):
            R=packet(b,q,j);fs=dict(factor(R));assert R%5!=0
            qs=sorted(fs);assert all(p in roots for p in qs)
            # Order check, including rejection of smaller q-power orders.
            for p in qs:
                assert pow(2,b*q**j,p)==p-1
                assert pow(2,b*q**(j-1),p)!=p-1
                assert (p-1)%(2*b*q**j)==0
            p=min(qs,key=lambda p:(data[p][1],p));h,t,d=data[p]
            assert d>1
            assert q**j < (13 if b==1 else 7)*d
            if q==5:assert t==0
            elif packet_valuation(b,q,j)==0:assert t==0
            else:assert t<=packet_valuation(b,q,j)
            selections.append((q**j,p,d));n_select+=1
        assert len(set(p for _,p,_ in selections))==len(selections)
        D=prod(d for h,t,d in data.values()); Ds=prod(d for _,_,d in selections)
        k=len(factor(u));K=13 if b==1 else 7
        assert D%Ds==0 and a<=2*K**k*Ds
        row={'a':a,'b':b,'root_count':len(roots),'direct_unique':direct_ok,'D':D,'D_selected':Ds,'selected':[list(x) for x in selections]}
        rows.append(row)
        if direct_ok:
            assert Ds>=prod(range(2,k+2))
            # epsilon=1/2 constant: use square of K_epsilon to stay rational.
            small=[p for p in range(3,K*K) if p!=5 and factor(p)==((p,1),)]
            C2=Fraction(4*K**(2*len(small)),prod(small))
            assert a*a<=C2*Ds**3
            strict.append(a)
    caps={}
    for K in (7,13):
        small=[p for p in range(3,K*K) if p!=5 and factor(p)==((p,1),)]
        cap=Fraction(16*K**(4*len(small)),prod(small)**2)
        # D<=sqrt(a), eps=1/2: a<= (2*K_eps)^4.
        caps[str(K)]={'small_primes':small,'bound_floor':cap.numerator//cap.denominator,'bound_exact':str(cap)}
    out={'status':'PACKET_CHILD_CAP_EXACT_REGRESSIONS_ACCEPTED','modular_valuation_cases':n_mod,'integer_packet_cases':n_int,'signed_transport_cases':n_transport,'synthetic_divisibility_cases':n_synth,'binary_source_rows':len(rows),'selected_prime_power_rows':n_select,'direct_unique_rows':strict,'source_rows':rows,'sqrt_D_cap_C1':caps,'scope':'source-only and synthetic regression cases, not original H2 solutions; universal result is paper proof'}
    print(json.dumps(out,indent=2,sort_keys=True))

if __name__=='__main__':main()
