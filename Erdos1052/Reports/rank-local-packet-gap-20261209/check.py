from fractions import Fraction as F
from itertools import combinations
from math import prod
from collections import Counter


def subsets(r):
    return [a for n in range(len(r)+1) for a in combinations(r,n)]


def phi_rad(r):
    return prod(q-1 for q in r)


def norm(beta,m,r):
    f=F(1)
    for sub in subsets(r):
        t=F(1)+F(1,beta**(m*prod(sub)))
        f=f*t if (len(r)-len(sub))%2==0 else f/t
    return f


def direct_cyclotomic(beta,m,r):
    parts={}
    for sub in subsets(r):
        n=prod(sub)
        v=beta**(m*n)+1
        den=prod(q for ss,q in parts.items() if set(ss).issubset(sub))
        assert v%den==0
        parts[sub]=v//den
    return parts[r]


def smooth(n,beta,gamma):
    for p in (beta,gamma):
        while n%p==0:n//=p
    return n==1


def vp(n,p):
    k=0
    while n%p==0:n//=p;k+=1
    return k


def factors(n):
    c=Counter();p=2
    while p*p<=n:
        while n%p==0:c[p]+=1;n//=p
        p=3 if p==2 else p+2
    if n>1:c[n]+=1
    return c


def divisors(n):
    d=[1]
    for p,k in factors(n).items():d=[v*p**i for v in d for i in range(k+1)]
    return sorted(d)


def phi(n):
    a=n
    for p in factors(n):a=a//p*(p-1)
    return a


def closure(Q):
    todo=[];seen=set()
    for p,k in factors(Q).items():
        if p not in (2,5):assert k==1;todo.append(p)
    while todo:
        p=todo.pop();assert p not in seen;seen.add(p)
        for q,k in factors(p+1).items():
            if q not in (2,5):assert k==1;todo.append(q)
    return seen


def main():
    c=Counter()
    radicals=subsets((3,5,7,11))
    for beta,gamma in ((2,5),(5,2)):
        for m in (1,2,3,4,6,8):
            for R in radicals:
                f=norm(beta,m,R);Q=direct_cyclotomic(beta,m,R)
                assert f==F(Q,beta**(m*phi_rad(R)))
                assert F(1,3)<=f<=3 and Q>1
                assert smooth(Q,beta,gamma)==(beta==2 and m==2 and not R)
                c['core_normalizations_and_smoothness']+=1
                for j in range(len(R)):
                    P=R[:j];q=R[j];sgn=(-1)**(len(R)-j)
                    g=norm(beta,m,P)**sgn
                    y=F(1,beta**(m*q))
                    assert F(1,3)<=g<=3
                    assert abs(f/g-1)<=3*y
                    c['prefix_tail_controls']+=1
                if R and beta==2:
                    expected=int(m%4==2 and R==(5,))
                    assert vp(Q,5)==expected
                    c['binary_core_LTE_controls']+=1
                if R and beta==5:
                    assert vp(Q,2)==0
                    c['five_core_LTE_controls']+=1
    for R in radicals:
        if len(R)>0 and len(R)%2==0:
            f=norm(2,2,R);y=F(1,4**min(R));gap=F(5,4)/f-1
            assert y/2<=gap<=2*y
            count=0
            for w in (0,1):
                h=0
                while 2**h*5**w<=129/y:
                    if 2**h*5**w>=1/(2*y):count+=1
                    h+=1
            assert count<=20
            c['smooth_exception_controls']+=1
    for beta,gamma in ((2,5),(5,2)):
        for L in (1,2,3,5,10,25,100):
            for H in (1,2,4,8,16,32):
                B=(2**(H+5))*(L+1)
                ss=F(0)
                for w in range(L+1):
                    h=0
                    while beta**h*gamma**w<=B+1:h+=1
                    ss+=F(beta,beta-1)*F(1,beta**h*gamma**w)
                ss*=4
                assert ss<F(1,2**(H+2)) and ss/(1-ss)<F(1,2**H)
                c['leaf_tail_controls']+=1
    for K in (10,100,2**50):
        for s in range(1,8):
            P=1
            for j in range(s):
                assert P<=(2*K)**(2**j-1)
                assert K*(2*K)*P+5<=(2*K)**(2**(s-1)+1)+5
                P=2*K*P*P
                c['prefix_recursion_controls']+=1
            assert (2*K)*P<=(2*K)**(2**s)
            assert (2*K)**(2**s)+(3*(2*K)**(2**(s-1)+1))**2<=10*(2*K)**(2**s+2)
    # Known exact E balances, all outside literal H2.
    for a,e in ((2,1),(6,1),(18,4)):
        A=closure(2**a+1);B=closure(5**e+1);P=A|B
        assert not A&B
        assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
        for beta,N in ((2,a),(5,e)):
            gamma=7-beta;b=N&-N;u=N//b;seen=set()
            for d in divisors(u):
                R=tuple(factors(d));m=b*d//prod(R)
                Q=direct_cyclotomic(beta,m,R)
                if beta==5 and d==1:continue
                S=closure(Q);assert not S&seen;seen|=S
                c_d=vp(Q,gamma)+sum(vp(p+1,gamma) for p in S)
                H_d=sum(vp(p+1,beta) for p in S)
                fs=prod((F(p+1,p) for p in S),start=F(1))
                assert Q*fs==beta**H_d*gamma**c_d
                assert norm(beta,m,R)*fs==F(beta)**(H_d-b*phi(d))*gamma**c_d
                c['known_E_packet_controls']+=1
        c['known_E_balances']+=1
    for k,v in sorted(c.items()):print(f'{k}={v}')
    print('TOTAL_CONTROL_GROUPS='+str(sum(c.values())))
    print('PASS')


if __name__=='__main__':main()
