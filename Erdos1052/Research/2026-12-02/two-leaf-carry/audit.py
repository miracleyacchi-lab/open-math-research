"""Exact controls for the new paper proof, not a universal proof by testing."""
from fractions import Fraction as F
from math import prod
from random import Random
import json
from pathlib import Path


def fac(n):
    out={};d=2
    while d*d<=n:
        while n%d==0:out[d]=out.get(d,0)+1;n//=d
        d+=1
    if n>1:out[n]=out.get(n,0)+1
    return out

def divisors(n):
    return [d for d in range(1,n+1) if n%d==0]

def mu(n):
    f=fac(n)
    return 0 if any(k>1 for k in f.values()) else (-1)**len(f)

def phi(n):
    return prod(p**(k-1)*(p-1) for p,k in fac(n).items())

def cyclo_value(b,d):
    num=den=1
    for j in divisors(d):
        m=mu(d//j); x=(1<<(b*j))+1
        if m==1:num*=x
        if m==-1:den*=x
    assert num%den==0
    return num//den

def v2(n):return (n&-n).bit_length()-1

# Negative-normalization envelope and first-order arithmetic.
envelopes=0
for M in range(6,257,2):
    y=F(1,2**M);s0=y**3/(1-y*y)
    assert (1+y)*(1-s0)>1
    assert (1+y)*(1-s0)>1+y-2*y**3
    assert (1+y)/(1-s0)<1+y+2*y**3<1+2*y<F(4,3)
    assert (1-2*y*y)/(1+y)>=1-y-y*y
    assert (1-y)*(1-2*y-y*y)>1-3*y
    assert F(2,3)/(1-y/2)<=1
    assert y*y/4>2*y**3
    envelopes+=8
assert F(11,14)==F(1,2)+F(1,4)+F(1,32)/(1-F(1,8))
assert F(11,14)+F(1,12)==F(73,84)<1-F(3,64)
assert F(11,14)+F(5,32)+F(1,48)==F(647,672)<1-F(3,1024)
assert F(63,32)>F(313,160)

packets=0
for b in (2,4,8,16):
    for d in range(3,102,2):
        rad=prod(fac(d));M=b*(d//rad)
        if M<6 or mu(rad)!=-1:continue
        Q=cyclo_value(b,d);R=F(Q,2**(b*phi(d)));y=F(1,2**M);s=y**3/(1-y*y)
        assert (1-s)/(1+y)<=R<=1/((1+y)*(1-s))
        assert 1+y-2*y**3<1/R<1+y+2*y**3
        packets+=1

# Synthetic arithmetic forest checks. Labels need not be prime, so these
# test only the expansion/reciprocal estimates that are independent of primality.
rng=Random(20261202); forests=vertices=0
for _ in range(800):
    M=2*rng.randrange(3,15); y=F(1,2**M)
    L=rng.randrange(1,9); offs=rng.sample(list(range(1,24,2)),L)
    # tuple: (label, leaf_set, normalized_position for unary-subtree, deficit)
    nodes=[];active=[]
    for c in offs:
        h=M+c;p=(1<<h)-1
        nodes.append((p,frozenset([c]),c,1));active.append(len(nodes)-1)
    for _j in range(rng.randrange(0,40)):
        r=rng.randrange(1,min(3,len(active))+1)
        take=rng.sample(active,r); children=[nodes[i] for i in take]
        h=2*rng.randrange(0,4)+1
        leaves=frozenset().union(*(x[1] for x in children))
        p=(1<<h)*prod(x[0] for x in children)-1
        if len(leaves)==1:
            assert r==1
            pos=children[0][2]+h;C=(children[0][3]<<h)+1
            assert p==(1<<(M+pos))-C
            first=next(iter(leaves));B=pos-first
            assert 1<=C<(1<<(B+1))
        else:pos=C=None
        nodes.append((p,leaves,pos,C))
        active=[i for i in active if i not in take]+[len(nodes)-1]
    A=sum((F(1,2**n[2]) for n in nodes if n[2] is not None),F(0))
    Su=sum((F(1,n[0]) for n in nodes if n[2] is not None),F(0))
    Sb=sum((F(1,n[0]) for n in nodes if n[2] is None),F(0))
    assert y*A<=Su<=y*A/(1-y)
    assert Sb<=y*y
    forests+=1;vertices+=len(nodes)

# Exhaustive finite two-ray carry controls, position lists each start odd
# and alternate parity. Exact numerator over 2^N, no rounding.
N=12; rays=[]
for mask in range(1<<N):
    pos=[i for i in range(1,N+1) if mask>>(i-1)&1]
    if pos and (pos[0]%2!=1 or any((b-a)%2!=1 for a,b in zip(pos,pos[1:]))):continue
    num=sum(1<<(N-i) for i in pos)
    rays.append((mask,num))
carry_pairs=near_one=pair_checks=0
for ix,(a,A) in enumerate(rays):
    for b,B in rays[ix:]:
        carry_pairs+=1;v=A+B
        if not 0<v<2**N:continue
        for M in range(6,N+1,2):
            if v<=2**N-3*2**(N-M):continue
            near_one+=1
            need=(1<<(M-3))-1
            assert ((a^b)&need)==need
            for i in range(0,M-4,2):
                pair=3<<i
                assert (a&pair)==pair or (b&pair)==pair
                pair_checks+=1

# Necessary cap M<=2D+2, then arithmetic of c+1. This is a regression
# of the general factorization proof; no finite cutoff assumed by it.
integers=cap_candidates=0; retained=[]
for c in range(3,200000,2):
    M=2*c;D=1<<v2(M+2);s=v2(c+1);integers+=1
    if M>2*D+2:continue
    cap_candidates+=1
    if s==1:assert c==5
    else:assert c==(1<<s)-1
    retained.append(c)
# If s+1 is not a power of 2, h2=2^(s+1)+1 is composite by algebra.
# If it is a power of 2 >=4, its parent is divisible by11.
fermat=0
for s in range(2,1025):
    k=s+1; m=k//(1<<v2(k))
    if m>1:
        d=1<<v2(k);r=(1<<d)+1
        assert pow(2,k,r)==r-1 and (1<<k)+1>r
    else:
        assert k>=4 and k%4==0
        Mplus2=1<<k
        assert Mplus2%10==6 and (pow(2,Mplus2+2,11)-3)%11==0
    fermat+=1
assert (1<<11)-1==23*89
assert 9%3==0
# Simple modular controls for the pure 2-steps obstruction, without
# constructing enormous labels. Test available Fermat base factors.
collision=0
for D,r in [(2,5),(4,17),(8,257),(16,65537),(32,641),(64,274177)]:
    assert pow(2,D,r)==r-1 and pow(2,2*D,r)==1
    for u in range(1,100,2):
        m=D*u
        assert (1+pow(2,2*D-1,r)*(pow(2,m,r)-1))%r==0
        collision+=1

# Prior pure-gap exact result, whose original archive hash manifest was checked separately.
old_path=Path(__file__).with_name('prior_half')/'verification.json'
old=json.loads(old_path.read_text())
assert old['halves']['pure']['packings']==398 and old['halves']['pure']['hits']==0
assert F(old['halves']['pure']['maxbelow'])<F(old['L'])
assert F(old['halves']['pure']['minabove'])>F(old['H'])
for q in range(7,202,2):
    f=F(5,4)/(1+F(1,2**(2*q)))
    assert F(old['L'])<=f<=F(old['H'])
print(json.dumps(dict(status='TWO_LEAF_CARRY_ARITHMETIC_CHECKS_PASSED',envelope_comparisons=envelopes,cyclotomic_packets=packets,synthetic_forests=forests,synthetic_vertices=vertices,carry_ray_masks=len(rays),carry_pairs=carry_pairs,near_one_cases=near_one,same_ray_pair_checks=pair_checks,integer_caps=integers,cap_candidates=cap_candidates,fermat_checks=fermat,modular_collisions=collision,pure_gap_prior_packings=398),indent=2,sort_keys=True))
