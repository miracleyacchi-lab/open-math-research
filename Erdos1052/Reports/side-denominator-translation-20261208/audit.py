"""Exact arithmetic regressions, not a finite search for H2 solutions."""
from math import gcd, isqrt
from random import Random
import json


def v2(x):
    assert x > 0
    return (x & -x).bit_length()-1


def factors(n):
    f={}
    d=2
    while d*d<=n:
        while n%d==0:
            f[d]=f.get(d,0)+1
            n//=d
        d+=1
    if n>1:f[n]=f.get(n,0)+1
    return f


def order(B):
    x=2%B;s=1
    while x!=1:
        x=x*2%B;s+=1
    return s


def rho(K):
    return 2 if K==0 else 4*5**(K-1)


def cycle_audit():
    counts=dict(denominators=0,cycles=0,states=0,all_odd_cycles=0,translation_cycles=0,parity_cycles=0,first_return_steps=0,wieferich_denominators_skipped=0)
    example=None
    for B in range(3,4001,6):
        f=factors(B)
        if f.get(3)!=1:continue
        qlist=[q for q in f if q>5]
        if any(f[q]!=1 or q%3!=1 for q in qlist):continue
        q=max(qlist,default=1)
        if q>1 and pow(2,q-1,q*q)==1:
            counts["wieferich_denominators_skipped"]+=1
            continue
        s=order(B)
        if q>1:
            assert s%q!=0
            assert pow(2,s,q*q)!=1
        unseen={a for a in range(1,B,2) if gcd(a,B)==1}
        counts['denominators']+=1
        counts['states']+=len(unseen)
        while unseen:
            A0=A=min(unseen);hs=[];C=0;S=0
            while True:
                unseen.remove(A)
                h=v2(A+B)
                A1=(A+B)>>h
                x=A
                for j in range(h):
                    x=(x+B*(x%2))//2
                    if j<h-1:assert x%2==0
                assert x==A1
                C+=1<<S;S+=h;hs.append(h)
                counts['first_return_steps']+=h
                A=A1
                if A==A0:break
            assert S==s and B*C==((1<<s)-1)*A0
            counts['cycles']+=1
            if all(h%2 for h in hs):
                assert q>1
                counts['all_odd_cycles']+=1
                if example is None:example=dict(B=B,A=A0,heights=hs,intercept=C)
            if q==1:
                assert any(h%2==0 for h in hs)
                counts['parity_cycles']+=1
            else:
                assert C%q!=0
                assert len({(A0+i*C)%q for i in range(q)})==q
                counts['translation_cycles']+=1
    return dict(counts=counts,all_odd_fixture=example)


def state_step(A,B,w,sign):
    h=v2(A+B)
    a=sign*((A+B)>>h);b=B*5**w
    g=gcd(a,b);a//=g;b//=g
    assert 0<abs(a)<b and a%2 and b%2 and gcd(a,b)==1
    assert b%3==0 and b%9!=0
    return h,a,b


def signed_audit():
    rng=Random(1052);prefixes=0;half_windows=0;negative_witnesses=0
    for _ in range(2000):
        K=rng.randrange(0,7);w0=rng.randrange(K+1)
        A=rng.choice([-1,1]);B=3*5**w0;spent=w0
        L=(6*5**K-1).bit_length();C=rho(K)+2*L
        S=0;N=0;hs=[];signs=[];vs=[]
        for i in range(rng.randrange(1,200)):
            h=v2(A+B)
            eligible=[w for w in range(K-spent+1) if (h+w)%2==1]
            if not eligible:break
            w=rng.choice(eligible);v=rng.randrange(K-spent-w+1)
            sign=rng.choice([-1,1]);h,a,b=state_step(A,B,w+v,sign)
            # Construct actual integer congruence, not actual prime labels.
            t=rng.randrange(2,20);mod=1<<t
            J=(sign*5**v)%mod+mod*rng.randrange(1,20)
            q=(a*pow(b,-1,mod))%mod+mod*rng.randrange(1,20)
            p=(1<<h)*5**w*J*q-1
            assert (B*p-A)%(mod<<h)==0 and v2(p+1)==h
            A,B=a,b;spent+=w+v;S+=h;N+=sign<0;hs.append(h);signs.append(sign);vs.append(v)
            assert S<=(K+N+1)*C-L
            prefixes+=1
        if S>4*L:
            T=2*S
            N0=max(0,(T+2*C-1)//(2*C)-K-1)
            assert N>=N0
            S0=0;bits=0
            for h,sign,v in zip(hs,signs,vs):
                S0+=h
                if sign<0:
                    t=T-S0
                    J=(1<<t)-5**v
                    assert J>=1<<(t-1) and J%(1<<t)==(-5**v)%(1<<t)
                    bits+=J.bit_length()-1
                    negative_witnesses+=1
            assert bits>=N0*(T//2-L-1)
            half_windows+=1
    return dict(prefixes=prefixes,half_windows=half_windows,negative_witnesses=negative_witnesses)


def negative_loop_audit():
    # Pure rational state -1/3 returns to itself with signed side -1.
    # These are synthetic congruences, not genuine prime trees.
    checks=0
    K=0;L=3;C=rho(K)+2*L
    for S in range(13,513):
        A=-1;B=3;T=2*S
        bits=0
        for i in range(S):
            h,a,b=state_step(A,B,0,-1)
            assert (h,a,b)==(1,-1,3)
            t=T-i-1
            J=(1<<t)-1
            bits+=J.bit_length()-1
            checks+=1
        N0=max(0,(T+2*C-1)//(2*C)-1)
        assert bits>=N0*(T//2-L-1)
    return dict(windows=500,negative_rows=checks)


def positive_side_audit():
    rng=Random(104);checks=0
    for _ in range(5000):
        B=3*5**rng.randrange(5)*rng.choice([1,7,13,19,7*13,7*19])
        while True:
            A=rng.randrange(1,B,2)
            if gcd(A,B)==1:break
        J=rng.choice([1,7,13,19,31,7*13]);w=rng.randrange(5)
        h=v2(A+B);a=(A+B)>>h;b=B*J*5**w;g=gcd(a,b);a//=g;b//=g
        assert 0<a<b and a%2 and b%2 and gcd(a,b)==1
        assert b%3==0 and b%9!=0
        t=rng.randrange(1,40);mod=1<<t
        q=(a*pow(b,-1,mod))%mod+mod*rng.randrange(1,20)
        p=(1<<h)*5**w*J*q-1
        assert (B*p-A)%(mod<<h)==0 and v2(p+1)==h
        checks+=1
    return dict(congruence_updates=checks)


def wieferich_audit(N=1000000):
    sieve=bytearray(b'\1')*(N+1);sieve[:2]=b'\0\0'
    for p in range(2,isqrt(N)+1):
        if sieve[p]:sieve[p*p:N+1:p]=b'\0'*((N-p*p)//p+1)
    hits=[p for p in range(3,N+1,2) if sieve[p] and pow(2,p-1,p*p)==1]
    assert hits==[1093,3511]
    paths=[[1093,547,137,3],[3511,439,11,3]]
    for path in paths:
        assert all(sieve[p] for p in path)
        assert all((p+1)%q==0 for p,q in zip(path,path[1:]))
    return dict(limit=N,odd_primes_tested=sum(sieve)-1,wieferich=hits,three_paths=paths)


if __name__=='__main__':
    print(json.dumps(dict(cycles=cycle_audit(),signed=signed_audit(),negative_loop=negative_loop_audit(),positive_side=positive_side_audit(),wieferich=wieferich_audit()),indent=2,sort_keys=True))
