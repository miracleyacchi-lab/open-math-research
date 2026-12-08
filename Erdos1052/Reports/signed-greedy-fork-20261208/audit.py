"""Exact signed reciprocal state and greedy-fork regression checks.
Formal states and synthetic labels are not actual H2 solutions.
"""
from functools import lru_cache
from math import gcd, isqrt
from random import Random
import json
import sys


def v2(x):
    x = abs(x)
    assert x != 0
    return (x & -x).bit_length() - 1


def ell(A, B):
    return max(v2(A+B), v2(A-B))


def L(K):
    return (6*5**K-1).bit_length()


def H(K):
    return 5**K+1+(3*K+2)*L(K)


def rho(b):
    return 2 if b == 0 else 4*5**(b-1)


def check_state(A, B):
    assert A and A % 2 and B > 0 and B % 2 and gcd(A,B)==1
    assert B % 3 == 0 and B % 9 != 0
    x=B//3
    while x%5==0:x//=5
    assert x==1


def step(A, B, w, z, eps):
    check_state(A,B)
    h=v2(A+B); m=w+z
    a=eps*((A+B)//(1<<h))*5**max(0,-m)
    b=B*5**max(0,m)
    g=gcd(a,b);a//=g;b//=g
    check_state(a,b)
    assert max(abs(a),b)<=max(abs(A),B)*5**(w+abs(z))
    return h,a,b


def signed_log(x,t):
    """Least absolute exponent, positive tie. Only canonical at t>=2."""
    if t<=1:return 1,0
    mod=1<<t;x%=mod
    eps=1 if x%4==1 else -1
    x=eps*x%mod
    j=0;y=1;g=5%mod
    for i in range(t-2):
        if (y-x)%(1<<(i+3)):
            j+=1<<i;y=y*g%mod
        assert (y-x)%(1<<(i+3))==0
        g=g*g%mod
    period=1<<(t-2)
    if 2*j>period:j-=period
    assert eps*pow(5,j,mod)%mod == eps*x%mod
    return eps,j


def initial(w,z,eps):
    m=w+z
    a=eps*5**max(0,-m);b=3*5**max(0,m)
    check_state(a,b)
    return a,b


def edges(A,B,rem):
    h=v2(A+B)
    for w in range(rem+1):
        if (h+w)%2==0:continue
        for z in range(-(rem-w),rem-w+1):
            c=w+abs(z)
            for eps in ((1,) if c==0 else (1,-1)):
                _,a,b=step(A,B,w,z,eps)
                yield h,a,b,rem-c


# For formal states, permitting either sign on positive-cost rows is a
# relaxation of the actual greedy strategy. Cost-zero rows are sign +.
@lru_cache(None)
def cost(A,B,rem):
    best=ell(A,B)
    for h,a,b,r in edges(A,B,rem):
        best=max(best,h+cost(a,b,r))
    return best


def initials(K):
    seen=set()
    for w in range(K+1):
        for z in range(-(K-w),K-w+1):
            c=w+abs(z)
            for eps in ((1,) if c==0 else (1,-1)):
                a,b=initial(w,z,eps)
                seen.add((a,b,K-c))
    return sorted(seen)


def iterative(K):
    seen={s:0 for s in initials(K)};stack=list(seen);ans=0
    while stack:
        A,B,r=stack.pop();S=seen[A,B,r]
        ans=max(ans,S+ell(A,B))
        assert max(abs(A),B)<=3*5**(K-r)
        for h,a,b,rem in edges(A,B,r):
            key=(a,b,rem);height=S+h
            assert height<=H(K)
            if height>seen.get(key,-1):
                seen[key]=height;stack.append(key)
    return ans,len(seen)


def dp_tests(Kmax):
    rows=[]
    for K in range(Kmax+1):
        c=max(cost(*s) for s in initials(K));c2,n=iterative(K)
        assert c==c2 and c<=H(K)+L(K)
        # If all paths cost <=K, first-fork degree and leaf count contradict
        # k>=3(c+1). Compute exact last k not excluded by these tests.
        cutoff=max(3,3*(c+1))
        def reject(k):
            T=k+1
            if T<=c:return False
            d=1+(1<<(T-c))
            return 4*d**3>9*((1<<k)+1)**2
        assert reject(cutoff)
        # Growth of both sides shows rejection persists at higher k:
        # d_min(k+1)=2*d_min(k)-1, ratio>=3/2 for d_min>=2;
        # for exact persistence use 2^(T-c)>2^(2k/3+1) beyond cutoff.
        last=max([k for k in range(3,cutoff) if not reject(k)],default=2)
        rows.append(dict(K=K,C_signed=c,states=n,conditional_k_upper=last,analytic_k_upper=3*(H(K)+L(K)+1)-1))
    return rows


def arithmetic_tests():
    rng=Random(1052)
    n_log=0;n_updates=0;n_ell=0;n_outside=0;n_cycle=0;n_cycle_states=0;n_forks=0;n_degree=0;n_threshold=0
    for t in range(2,12):
        mod=1<<t;period=1<<(t-2)
        for x in range(1,mod,2):
            e,z=signed_log(x,t)
            assert e*pow(5,z,mod)%mod==x and 2*abs(z)<=period
            j=z%period
            assert abs(z)==min(j,period-j)
            assert z==0 if x in (1,mod-1) else z!=0
            n_log+=1
    for _ in range(6000):
        j=rng.randrange(9);B=3*5**rng.randrange(j+1)
        while True:
            A=rng.randrange(-3*5**j,3*5**j+1)
            if A%2 and gcd(A,B)==1:break
        w=rng.randrange(5);z=rng.randrange(-4,5);eps=rng.choice([1,-1])
        h,a,b=step(A,B,w,z,eps)
        t=rng.randrange(2,40);mod=1<<t
        J=(eps*pow(5,z,mod))%mod+mod*rng.randrange(1,20)
        child=a*pow(b,-1,mod)%mod+mod*rng.randrange(1,20)
        p=(1<<h)*5**w*J*child-1
        assert (p*B-A)%(mod<<h)==0 and v2(p+1)==h
        n_updates+=1
        m=rng.randrange(1,100);M=1<<t
        R=A*pow(B,-1,M)%M
        assert (pow(R,m,M) in (1,M-1)) == ((ell(A,B)+v2(m))>=t)
        n_ell+=1
        # Check zero-cost descent to (0,B) (ignore h parity, making it easier).
        A0=A;S=0
        while not 0<A0<B:
            h,A0,B0=step(A0,B,0,0,1)
            assert B0==B;S+=h
            assert S<=2*L(j)
            n_outside+=1
    for b in range(7):
        B=3*5**b
        unseen={a for a in range(1,B,2) if gcd(a,B)==1}
        while unseen:
            a0=a=min(unseen);S=0;even=False
            while True:
                unseen.remove(a);h,a,B0=step(a,B,0,0,1)
                assert B0==B;S+=h;even|=h%2==0;n_cycle_states+=1
                if a==a0:break
            assert S==rho(b) and even;n_cycle+=1
    for k in range(3,401):
        # Exact degree cutoff by cubic; no floating rounding.
        b=1<<k
        lo,hi=0,1<<((2*k+2)//3+3)
        while hi-lo>1:
            m=(lo+hi)//2
            if 4*m**3<=9*(b+1)**2:lo=m
            else:hi=m
        assert 4*lo**3<=9*(b+1)**2<4*(lo+1)**3
        assert lo**3<1<<(2*k+3)
        n_degree+=1
    # Synthetic fork at sufficiently high remaining precision, ensure at
    # least one nonzero absolute virtual exponent. No primality claims.
    for _ in range(3000):
        k=rng.randrange(12,50);t=k+1
        B=3*5**rng.randrange(3);A=rng.choice([-1,1])
        if 3*(t-ell(A,B))<=2*k+3:continue
        d=rng.randrange(2,30);assert 4*d**3<=9*((1<<k)+1)**2
        mod=1<<t;R=A*pow(B,-1,mod)%mod
        q=[2*rng.randrange(1,10000)+1 for _ in range(d-1)]
        P=1
        for x in q:P=P*x%mod
        q.append(R*pow(P,-1,mod)%mod)
        vs=[signed_log(R*pow(x,-1,mod)%mod,t)[1] for x in q]
        assert any(vs);n_forks+=1
    for K in range(4,100):
        assert H(K)+L(K)+1<=2*5**K
        n_threshold+=1
    return dict(signed_log_checks=n_log,signed_update_checks=n_updates,signed_order_checks=n_ell,exterior_zero_steps=n_outside,pure_cycles=n_cycle,pure_cycle_states=n_cycle_states,synthetic_fork_checks=n_forks,degree_bounds=n_degree,threshold_checks=n_threshold)


if __name__=='__main__':
    kmax=int(sys.argv[1]) if len(sys.argv)>1 else 8
    print(json.dumps(dict(budgets=dp_tests(kmax),checks=arithmetic_tests(),memo_states=cost.cache_info().currsize),sort_keys=True,indent=2))
