"""Exact regression checks, not a universal proof or a search for H2 solutions."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import gcd, prod
from random import Random
import json
import sympy as sp

cnt=Counter()
rng=Random(105212081456)

def v2(n):
    assert n>0
    return (n & -n).bit_length()-1

def l5(w): return (5**w).bit_length()-1

def affine(word):
    a,b=1,0
    for h in word: a,b=2**h*a,2**h*b+1
    return a,b

def gcd_plus(a,b):
    g=gcd(a,b)
    return 2**g+1 if (a//g)%2 and (b//g)%2 else 1

# Tuple fields: q,A,B,t,delta,W,full_height,deficit.
def algebra_check(a,blocks):
    n=2**a+1
    r=len(blocks)
    q,A,B,t,delta,W,T,df=zip(*blocks)
    Q=prod(q);assert n%Q==0
    R=n//Q;L=prod(x-1 for x in A);Bp=prod(B);S=sum(x.bit_length()-1 for x in A)
    WA=sum(W);D=sum(df);tmin=min(t);ts=sum(t)
    assert all(Ai==1<<(Ai.bit_length()-1) and 1<=Bi<Ai and Bi%2 for Ai,Bi in zip(A,B))
    assert all(Ti==ti+di and di>=0 and di0>0 for Ti,ti,di,di0 in zip(T,t,df,delta))
    assert all((Ai-1)*qi==(1<<ti)*di+Bi for Ai,qi,ti,di,Bi in zip(A,q,t,delta,B))
    assert all(di<(Ai-1)*(1<<dfi)*5**wi for di,Ai,dfi,wi in zip(delta,A,df,W))
    assert a>=ts
    assert R*prod((1<<ti)*di+Bi for ti,di,Bi in zip(t,delta,B))==L*n
    C=R*Bp-L
    assert C%(1<<tmin)==0
    cnt['exact_source_and_constant_congruences']+=1
    if C==0:
        cnt['constant_cancellation_controls']+=1
        if r>=2:
            gap=Bp*(1<<(a-ts))-prod(delta)
            mid=Fraction(0)
            for mask in range(1,(1<<r)-1):
                J=[i for i in range(r) if (mask>>i)&1]
                K=[i for i in range(r) if not (mask>>i)&1]
                mid+=Fraction(prod(delta[i] for i in J)*prod(B[i] for i in K),1<<sum(t[i] for i in K))
            assert gap==mid and gap>=1
            assert mid< Fraction((1<<(S+r+D))*5**WA,1<<tmin)
            assert tmin<=S+r+D+l5(WA)
            cnt['positive_middle_term_controls']+=1
        else:
            assert delta[0]==B[0]*2**(a-t[0])
            cnt['single_constant_cancellation_controls']+=1
    elif tmin>=S:
        assert C>=1<<tmin
        assert R*Bp>=L+(1<<tmin)
        assert R*(1<<S)>1<<tmin
        cnt['residual_lower_bound_controls']+=1
    return C,S,tmin

# Genuine intrinsic closure, rejecting every repeated ordinary supply.
@lru_cache(None)
def tree(p):
    if p in (2,5) or not sp.isprime(p): return None
    f=sp.factorint(p+1);H=f.pop(2,0);W=f.pop(5,0);V={p}
    for q,k in f.items():
        U=tree(int(q))
        if k!=1 or U is None or V&U[2]:return None
        H+=U[0];W+=U[1];V.update(U[2])
    assert Fraction(2**H*5**W,p)==prod(Fraction(q+1,q) for q in V)
    return H,W,frozenset(V)

@lru_cache(None)
def source(a):
    f=sp.factorint(2**a+1);c=f.pop(5,0);H=0;W=0;V=set();roots=[]
    for q,k in f.items():
        q=int(q);U=tree(q)
        if k!=1 or U is None or V&U[2]:return None
        H+=U[0];W+=U[1];V.update(U[2]);roots.append(q)
    X=c+W;Y=a-H
    assert Fraction(2**H*5**X,2**a+1)==prod(Fraction(p+1,p) for p in V)
    return sorted(roots),c,X,Y,H,W,frozenset(V)

def blocks_at_root(q):
    # Read actual pure unary rows downwards, test all possible periodic suffixes.
    h=[];p=q;out=[]
    while True:
        z=p+1;b=v2(z);p1=z>>b
        if p1 in (1,5) or not sp.isprime(p1):break
        h.append(b);p=p1
        H,W,_=tree(p);word=tuple(reversed(h));y=sum(word)
        for d in range(1,len(word)+1):
            k=len(word)//d
            if k*d!=len(word) or word!=word[:d]*k:continue
            A,B=affine(word[:d]);s=sum(word[:d]);D=(A-1)*p-B
            assert D>0 and (A**k*D+B)==q*(A-1)
            u=min(H,v2(D));df=H-u;t=u+y;delta=D>>u
            out.append(((q,A,B,t,delta,W,H+y,df),p,k,s,H,y))
            cnt['genuine_local_root_period_descriptions']+=1
    return out

# All genuine admissible binary sources through a modest test range, not a bound.
examples=[]
for a in range(1,73):
    S=source(a);cnt['binary_source_inputs']+=1
    if S is None:continue
    roots,c,X,Y,H,W,V=S;cnt['ordinary_admissible_sources']+=1
    if Y<1 or X<1 or Y!=l5(X):continue
    cnt['phase_compatible_binary_sources']+=1
    choices=[blocks_at_root(q) for q in roots]
    for group in choices:
        for b,p,k,s,Hp,y in group:
            C,S0,tmin=algebra_check(a,[b]);assert S0==s
            T=b[6];d=b[7];Wp=b[5];q=b[0]
            if C==0:
                assert k==1
                cnt['genuine_single_descent_cases']+=1
            else:
                assert 2*T<=a+s+d-l5(Wp)
                assert (2*k-1)*s+Hp<=a
                cnt['genuine_single_nonresonant_cases']+=1
            if len(examples)<12:examples.append(dict(a=a,root=q,p=p,k=k,s=s,H=Hp,W=Wp,deficit=d,constant_zero=C==0))
    for i,j in combinations(range(len(choices)),2):
        for b,*_ in choices[i]:
            for z,*_ in choices[j]:
                C,S0,tmin=algebra_check(a,[b,z]);T=b[6]+z[6];D=b[7]+z[7];WA=b[5]+z[5]
                assert T+tmin<=a+S0+2+D
                if tmin>S0+2+D+l5(WA):
                    assert C>0 and T+tmin<=a+S0-l5(WA)
                cnt['genuine_two_block_controls']+=1

for n in (60,87360,146361946186458562560000):
    f=sp.factorint(n);a=f.pop(2);e=f.pop(5);P=set(map(int,f))
    assert all(k==1 for k in f.values())
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
    roots,c,X,Y,H,W,V=source(a)
    assert V<=P and e-sum(tree(p)[1] for p in sp.factorint(5**e+1) if p!=2)==X
    assert sum(v2(p+1) for p in P-V)==Y
    cnt['known_E_outside_H2']+=1

# Integer-only fixtures: choose genuine divisors of 2^a+1 but allow composite
# groups and artificial A,B and W. These exercise the algebraic lemma only.
for _ in range(1800):
    a=rng.randrange(3,57);n=2**a+1;fs=sp.factorint(n)
    factors=[int(p) for p,k in fs.items() for _j in range(k)]
    if not factors:continue
    rng.shuffle(factors);r=rng.randrange(1,min(5,len(factors))+1)
    groups=[1]*r
    for j,p in enumerate(factors):
        k=rng.randrange(r+1) if j>=r else j
        if k<r:groups[k]*=p
    blocks=[]
    for q in groups:
        if rng.randrange(3)==0:A=2;B=1
        else:
            s=rng.randrange(1,8);A=2**s;B=rng.randrange(1,A,2)
        Z=(A-1)*q-B
        if Z<=0:break
        t=min(v2(Z),rng.randrange(1,9));delta=Z>>t
        df=rng.randrange(0,4);W=0
        while delta>=(A-1)*2**df*5**W:W+=1
        blocks.append((q,A,B,t,delta,W,t+df,df))
    if len(blocks)==r and sum(b[3] for b in blocks)<=a:
        algebra_check(a,blocks);cnt['synthetic_exact_source_models']+=1

# Check the exact degenerate return word and consecutive odd-index obstruction.
# These local prime paths are not asserted to be unitary perfect numbers.
for g in range(1,17):
    R=2**g+1
    primitive=(g+1,)+(1,)*(g-1)
    Ap,Bp=affine(primitive)
    assert Ap==2**(2*g) and R*Bp==Ap-1
    for m in range(1,7):
        word=primitive*m;A,B=affine(word);s=sum(word)
        assert R*B==A-1
        bits=[i for i in range(s) if B>>i&1]
        rev=[bits[j+1]-bits[j] for j in range(len(bits)-1)]+[s-bits[-1]]
        assert tuple(reversed(rev))==word
        cnt['canonical_return_word_controls']+=1
    for z in range(3,18,2):
        b=g*z;p=(2**b+1)//R
        for j in range(1,5):
            q=(2**(b+2*g)+1)//R
            assert q==Ap*p-Bp
            assert gcd_plus(b,b+2*g*j)==gcd(2**b+1,2**(b+2*g*j)+1)
            p=q;b+=2*g
            cnt['return_affine_and_gcd_controls']+=1
        end=[(2**(g*(z+2*j))+1)//R for j in range(5)]
        # Every composite odd index has a proper geometric-quotient factor.
        for j,q in enumerate(end):
            w=z+2*j
            if not sp.isprime(w):
                d=int(min(sp.factorint(w)));p=(2**(g*d)+1)//R
                assert 1<p<q and q%p==0
                cnt['composite_index_factor_controls']+=1
        if all(sp.isprime(q) for q in end[:3]):
            assert z==3 and not sp.isprime(end[3]);cnt['three_prime_endpoint_arithmetic_controls']+=1
# If two quotient endpoints are prime, odd prime divisors of g are impossible.
for g in range(1,65):
    for ell in sp.factorint(g):
        if ell==2:continue
        for r0 in (3,5,7,11,13,17):
            if r0==ell:continue
            u=g//ell
            v=(2**(u*r0)+1)//(2**u+1);w=(2**(g*r0)+1)//(2**g+1)
            assert 1<v<w and w%v==0
            cnt['odd_factor_quotient_obstructions']+=1
# For g dyadic >=16, two successive primitive periods cannot both avoid 11.
assert len({pow(2,j,11) for j in range(10)})==10
for t in range(4,500):
    g=1<<t;A=pow(2,g,11);assert A!=1
    for p in range(1,11):
        first=[(1+pow(2,j,11)*(A*p-1))%11 for j in range(1,11)]
        if 0 not in first:
            assert A*p%11==1
            p2=(1+A*(A*p-1))%11
            assert p2==1
            assert any((1+pow(2,j,11)*(A*p2-1))%11==0 for j in range(1,11))
        cnt['two_period_mod11_controls']+=1
assert (2**(3*8)+1)//(2**8+1)==97*673
assert 2**(4+1)*((2**12+1)//(2**4+1))-1==11*701
assert (2**10+1)//5==5*41
# At g=1, the only possible two-step start is p=3, which is also in R=3.
assert 3*43==2**7+1 and tree(43)[2]==frozenset([3,11,43])
cnt['small_dyadic_double_return_controls']+=4
print(json.dumps({'counts':dict(sorted(cnt.items())),'examples':examples},indent=2,sort_keys=True))
