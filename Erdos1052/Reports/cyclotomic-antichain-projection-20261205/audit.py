from functools import lru_cache
from math import prod, gcd
import random,json
import sympy as s
z=s.Symbol('z')
rng=random.Random(10522026120531)

@lru_cache(None)
def tree(p,b):
    f=s.factorint(p+1)
    h=int(f.pop(b,0)); w=int(f.pop(7-b,0))
    if any(v!=1 for v in f.values()): raise ValueError('repeated prime')
    return h,w,tuple(tree(int(c),b) for c in sorted(f))

def labels(t,b):
    h,w,ch=t
    sub=[labels(c,b) for c in ch]
    p=b**h*(7-b)**w*prod(a[0] for a in sub)-1
    return [p]+[x for a in sub for x in a]

def enc(t,b,n,q):
    h,w,ch=t
    # Elementary admissible reserve, no dependence on the previous path algorithm.
    a=int(b==2 and w==0)
    assert a<=h
    cc=[enc(c,b,n,q) for c in ch]
    H=h-a+sum(x[0] for x in cc)
    J,r=divmod(q*H,n)
    assert J>=sum(x[1] for x in cc)
    D=max(r,sum(x[2] for x in cc))
    M=b**a*(7-b)**w*prod(x[3] for x in cc)
    P=s.Poly(b**h*(7-b)**w,z)
    for x in cc: P*=x[4]
    P-=s.Poly(z**J,z)
    assert P.eval(1)==labels(t,b)[0]
    return H,J,D,M,P

@lru_cache(None)
def coeffs(m):
    return tuple(map(int,s.Poly(s.cyclotomic_poly(m,z),z).all_coeffs()))

@lru_cache(None)
def factor(b,n,q,m):
    g=gcd(n,q); n0=n//g; q0=q//g
    c=coeffs(m); d0=len(c)-1
    U=s.Poly.from_dict({(q0*(d0-i),):a*b**(n0*i) for i,a in enumerate(c) if a},z)
    assert U.is_monic
    assert s.Poly(z**q+b**n,z).rem(U).is_zero
    return U,sum(map(abs,c))

def check(t,b,n,q,m,actual_p=None):
    H,J,D,M,P=enc(t,b,n,q)
    U,B=factor(b,n,q,m); d=U.degree()
    R=abs(int(s.resultant(U,P))); assert R>0
    v=(d*(q*H-D)+q-1)//q
    assert v>=0 and R%b**v==0
    S=R//b**v
    # Exact integer version of S <= b^(dD/q) M^d B^J.
    assert S**q <= b**(d*D)*M**(d*q)*B**(J*q)
    if actual_p is not None:
        assert U.eval(1)%actual_p==0 and S%actual_p==0
        assert actual_p**q<=b**(d*D)*M**(d*q)*B**(J*q)
    return d<q, B==2, m

counts={'local_prime_trees':0,'local_selected_resultants':0,'strict_degree_reductions':0,'binary_local':0,'five_local':0,'synthetic_selected_resultants':0,'synthetic_strict_degree_reductions':0,'prime_power_coefficient_checks':0,'host_multiple_cases':0,'max_local_vertices':0}
for b in (2,5):
    for p0 in s.primerange(3,2500):
        p=int(p0)
        if p in (2,5): continue
        order=int(s.n_order(b,p))
        if order%2 or order>200: continue
        try: t=tree(p,b)
        except ValueError: continue
        ls=labels(t,b)
        if len(ls)!=len(set(ls)) or prod(x+1 for x in ls)>=2*prod(ls): continue
        counts['local_prime_trees']+=1
        counts['binary_local' if b==2 else 'five_local']+=1
        counts['max_local_vertices']=max(counts['max_local_vertices'],len(ls))
        for k in (1,3):
            n=order//2*k
            for q in (1,2,3,4,5,6,7,9,12):
                n0=n//gcd(n,q)
                m=order//gcd(order,n0)
                small,_,_=check(t,b,n,q,m,p)
                counts['local_selected_resultants']+=1
                counts['strict_degree_reductions']+=int(small)
                counts['host_multiple_cases']+=int(k>1)

def synth(b,d):
    ch=tuple(synth(b,d-1) for _ in range(rng.randrange(3))) if d else ()
    if b==2:
        w=rng.randrange(3); h=rng.randrange(2 if not ch and not w else 1,5)
    else:
        h=rng.randrange(5); w=rng.randrange(1,4)
    return h,w,ch
for b in (2,5):
    for _ in range(80):
        t=synth(b,3); n=rng.randint(1,48); q=rng.randint(1,14); g=gcd(n,q)
        for m0 in s.divisors(2*g):
            m=int(m0)
            if g%m==0: continue
            small,_,_=check(t,b,n,q,m)
            counts['synthetic_selected_resultants']+=1
            counts['synthetic_strict_degree_reductions']+=int(small)
for l in (3,5,7,11,13):
    for k in range(1,4):
        q=l**k
        for j in range(k+1):
            m=2*l**j
            c=coeffs(m)
            assert sum(map(abs,c)) <= l
            assert len(c)-1<=q-q//l
            counts['prime_power_coefficient_checks']+=1
print(json.dumps(counts,sort_keys=True))
