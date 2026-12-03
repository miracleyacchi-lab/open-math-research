from fractions import Fraction as Q
from math import prod, gcd
from itertools import combinations, product
import json

def divs(n):
    return [d for d in range(1,n+1) if n%d==0]
def factor(n):
    p=2; out={}
    while p*p<=n:
        while n%p==0:out[p]=out.get(p,0)+1;n//=p
        p+=1
    if n>1:out[n]=1
    return out
def mu(n):
    f=factor(n)
    return 0 if any(v>1 for v in f.values()) else (-1)**len(f)
def phi(n):
    return prod((p-1)*p**(k-1) for p,k in factor(n).items())
def rad(n): return prod(factor(n))
def mob(m,R,eps):
    return prod(Q(5**(m*v)+1,5**(m*v))**(eps*mu(v)) for v in divs(R))
counts=dict(packet=0, core_gap=0, separation=0, tail=0, groups=0, caps=0)
# independent integer recursive division, normalized formula and elementary rational gap
for b in (1,2,4,8):
    A={}
    for d in range(1,126,2):
        A[d],rem=divmod(5**(b*d)+1,prod(A[t] for t in divs(d) if t!=d))
        assert rem==0
        D=b*phi(d); m=b*d//rad(d); R=rad(d); f=Q(A[d],5**D)
        assert f==mob(m,R,mu(R)) and Q(3,4)<=f<=Q(4,3)
        assert A[d]>2 and gcd(A[d],5)==1 and A[d]%4!=0
        counts['packet']+=1
        for c in range(1,11):
            targets=[Q(2**c,5**z) for z in range(c+1) if Q(3,4)<=Q(2**c,5**z)<Q(8,3)]
            assert len(targets)<=1
            for T in targets:
                for R0 in (f,1/f):
                    assert abs(T-R0)/max(T,R0)>=Q(3,16*5**(D+c))
                    counts['core_gap']+=1
# compare exact ratios rather than logarithms (stronger sufficient inequalities in these controls)
primes=(3,5,7,11)
rs=[prod(p for p,k in zip(primes,mask) if k) for mask in product((0,1),repeat=len(primes))]
for m in (1,2,3,4,7):
    vals={R:mob(m,R,1) for R in rs}
    for R,S in combinations(rs,2):
        q=min(p for p in primes if (R%p==0)!=(S%p==0))
        f,g=vals[R],vals[S]
        assert abs(f-g)/max(f,g)>=Q(3,4*5**(m*q))
        counts['separation']+=1
        if S%R==0:
            ratio=f/g
            assert abs(ratio-1)/min(ratio,1)<=Q(2,5**(m*q))
            counts['tail']+=1
        elif R%S==0:
            ratio=g/f
            assert abs(ratio-1)/min(ratio,1)<=Q(2,5**(m*q))
            counts['tail']+=1
for exps in product(range(5),repeat=4):
    groups={}
    for ds in product(*(range(e+1) for e in exps)):
        m=prod(p**max(0,j-1) for p,j in zip(primes,ds))
        groups.setdefault(m,[]).append(ds)
    for m, members in groups.items():
        r=sum(e>0 and m%p!=0 for p,e in zip(primes,exps))
        assert len(members)==2**r
    assert sum(map(len,groups.values()))==prod(e+1 for e in exps)
    counts['groups']+=1
for C in range(1,101):
    M=C+4;k=(8*C-1).bit_length();B=M
    for _ in range(k-1): B*=B+M
    L=B+M
    assert 2*C*4<=2**k and L<=(2*M)**(8*C)
    assert M*L+1>=M*B+C+3
    counts['caps']+=1
print(json.dumps(counts,sort_keys=True))
