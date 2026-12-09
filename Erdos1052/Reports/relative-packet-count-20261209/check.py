from fractions import Fraction as F
from itertools import combinations
from math import prod
from collections import Counter


def subsets(a):
    return [t for n in range(len(a)+1) for t in combinations(a,n)]


def norm(beta,m,R):
    ans=F(1)
    for zset in subsets(R):
        z=prod(zset)
        t=F(1)+F(1,beta**(m*z))
        ans=ans*t if (len(R)-len(zset))%2==0 else ans/t
    return ans


def factors(n):
    out=Counter()
    p=2
    while p*p<=n:
        while n%p==0:
            out[p]+=1;n//=p
        p=3 if p==2 else p+2
    if n>1:out[n]+=1
    return out


def divisors(n):
    d=[1]
    for p,k in factors(n).items():d=[x*p**i for x in d for i in range(k+1)]
    return sorted(d)


def phi(n):
    v=n
    for p in factors(n):v=v//p*(p-1)
    return v


def packets(beta,b,u):
    q={}
    for d in divisors(u):
        a=beta**(b*d)+1
        den=prod(q[t] for t in q if d%t==0)
        assert a%den==0
        q[d]=a//den
    return q


def ceil_log2(n):return (n-1).bit_length()


def bounds(L):
    M=3*L+4
    P=(L+1)*(3*L+11+ceil_log2(L+1))
    B=(L+1)*(1+ceil_log2(10000*(L+1)))
    return M,P,B


def tail(beta,gamma,L,B):
    s=F(0)
    for k in range(L+1):
        # Include the relaxed own-exponent range j>=0, even for beta=2.
        j=0
        while beta**j*gamma**k<=B+1:j+=1
        s+=F(beta,beta-1)*F(1,beta**j*gamma**k)
    return 4*s


def closure(Q):
    seen=set()
    todo=[]
    for p,k in factors(Q).items():
        if p not in (2,5):
            assert k==1;todo.append(p)
    while todo:
        p=todo.pop();assert p not in seen;seen.add(p)
        for q,k in factors(p+1).items():
            if q not in (2,5):
                assert k==1;todo.append(q)
    return seen


def vp(n,p):
    k=0
    while n%p==0:n//=p;k+=1
    return k


def run():
    counts=Counter()
    # Independently recover cyclotomic integer factors via exact division.
    for beta in (2,5):
        for b in (1,2,4,8,16):
            for u in (1,3,5,7,9,15,21,25,27,35,45,63):
                for d,q in packets(beta,b,u).items():
                    R=tuple(factors(d));m=b*d//prod(R)
                    f=norm(beta,m,R)
                    assert f==F(q,beta**(b*phi(d)))
                    assert F(1,3)<=f<=3
                    counts['normalizations']+=1
    # Compare same-sign radicals at their first differing prime.
    rs=subsets((3,5,7,11))
    for beta in (2,5):
        for m in (1,2,3,4,6):
            vals={R:norm(beta,m,R) for R in rs}
            for R,S in combinations(rs,2):
                if len(R)%2!=len(S)%2:continue
                ell=min(set(R)^set(S));y=F(1,beta**(m*ell))
                p,q=sorted((vals[R],vals[S]));ratio=q/p
                assert 1+y/2<ratio<=1+2*y
                assert y/6<q-p<=6*y
                counts['radical_ratio_pairs']+=1
                # Closest-packet gap estimates with synthetic nonnegative slack.
                for slack in (F(0),y/17,y,7*y,F(1,4)):
                    T=q+slack;z=slack+y
                    f=q if False else p
                    assert z/18<=(T-f)/f<=18*z
                    counts['closest_gap_controls']+=1
    # Exact leaf tail and interval bounds at variable scales.
    for beta,gamma in ((2,5),(5,2)):
        for L in (1,2,3,5,8,13,20,40):
            M,P,Bn=bounds(L)
            for z in (F(17),F(1),F(1,2),F(1,5**L),F(1,2**(7*L)),F(13,97)):
                B=F(512*(L+1),1)/z
                s=tail(beta,gamma,L,B)
                assert s<z/64 and s/(1-s)<z/18
                n=0
                for k in range(L+1):
                    j=0
                    t=gamma**k
                    while t<=B+1:
                        if t>=F(1,18)/z:n+=1
                        j+=1;t*=beta
                assert n<=Bn
                counts['leaf_tail_and_interval']+=1
            # Exact rational signature separation in each orientation.
            for c in range(1,L+1):
                for j in range(-4*L-5,6):
                    T=F(beta)**j*gamma**c
                    if F(1,3)<=T<=6:
                        assert T!=1 and abs(T-1)>=F(1,3*5**L)
                        counts['signatures']+=1
            assert 2*F(1,beta**(M+1))<F(1,6*5**L)
            counts['large_m_cutoffs']+=1
    # Explicit bound on the universal numerical constants, checked here for
    # a wide finite range; the report gives an analytic proof for every L.
    for L in range(1,2001):
        M,P,Bn=bounds(L)
        assert M<=7*L and P<=30*L*L
        # 1+ceil(log2(10000(L+1))) <= 16+log2(L+1).
        assert (10000*(L+1)).bit_length()<=15+ceil_log2(L+1)
        counts['constant_profiles']+=1
    assert 36**4>=1620000
    # Reconstruct actual small exact E balances from both sources.
    for a,e in ((2,1),(6,1),(18,4)):
        D2=closure(2**a+1);D5=closure(5**e+1)
        assert not D2&D5
        P=D2|D5
        assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
        X=vp(2**a+1,5)+sum(vp(p+1,5) for p in D2)
        Y=sum(vp(p+1,2) for p in D5)
        assert 2**Y<5**X<2**(Y+1)
        for beta,N,Z in ((2,a,X),(5,e,Y)):
            gamma=7-beta
            b=N&-N;u=N//b
            actual=[];seen=set()
            for d,Q in packets(beta,b,u).items():
                if beta==5 and d==1:continue
                S=closure(Q);assert not seen&S;seen|=S
                c=vp(Q,gamma)+sum(vp(p+1,gamma) for p in S)
                if c>0:actual.append(c)
                f=norm(beta,b*d//prod(factors(d)),tuple(factors(d)))
                h=sum(vp(p+1,beta) for p in S)
                Fs=prod((F(p+1,p) for p in S),start=F(1))
                assert Q*Fs==beta**h*gamma**c
                assert f*Fs==F(beta)**(h-b*phi(d))*gamma**c
                counts['genuine_packets']+=1
            for L in range(1,6):
                M,PL,BL=bounds(L);r=len(factors(u))
                assert sum(1<=c<=L for c in actual)<=PL+20*M*L*(1+r*BL)
                counts['genuine_count_controls']+=1
        counts['known_E_outside_H2']+=1
    for k,v in sorted(counts.items()):print(f'{k}={v}')
    print('TOTAL_CONTROL_GROUPS='+str(sum(counts.values())))
    print('PASS')


if __name__=='__main__':run()
