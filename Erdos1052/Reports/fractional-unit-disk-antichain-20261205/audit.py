from functools import lru_cache
from math import prod
import json, random
import sympy as s
z=s.Symbol('z')
rng=random.Random(105220261205)

def size(t):
    return 1+sum(size(c) for c in t[2])

def label(t,beta):
    h,w,ch=t
    return beta**h*(7-beta)**w*prod(label(c,beta) for c in ch)-1

# Reserve allocation on leaf-to-ancestor paths. First child continues a path.
def reserves(t,beta):
    path=[]; t0=t
    while True:
        path.append(t0)
        if not t0[2]: break
        t0=t0[2][0]
    k=min(len(path)-1,(len(path)-1).bit_length())
    R={}
    for pos,u in enumerate(reversed(path)):
        h,w,ch=u
        R[id(u)]=0 if beta==5 or w else (2 if pos==0 else int(pos<=k))
        for c in ch[1:]: R.update(reserves(c,beta))
    return R

def check(t,beta,n,q,R):
    def rec(u):
        h,w,ch=u; a=R[id(u)]; assert 0<=a<=h
        cc=[rec(v) for v in ch]
        H=h-a+sum(x[0] for x in cc); J,r=divmod(q*H,n)
        j=J-sum(x[1] for x in cc); assert j>=0
        D=max(r,sum(x[2] for x in cc))
        m=beta**a*(7-beta)**w
        M=m*prod(x[3] for x in cc)
        baseline=m*prod(x[4] for x in cc)-1; assert baseline>=1
        P=s.Poly(beta**h*(7-beta)**w,z)
        for x in cc: P*=x[5]
        P-=s.Poly(z**J,z)
        assert P.eval(1)==label(u,beta)
        assert D<=q*H and P.degree()<=J
        return H,J,D,M,baseline,P
    H,J,D,M,base,P=rec(t)
    T=s.Poly(z**q+beta**n,z)
    result=abs(int(s.resultant(T,P)))
    assert result>0
    d=beta**(q*H-D)
    assert result%d==0
    stripped=result//d
    assert stripped<=beta**D*M**q*2**J
    p=label(t,beta)
    if pow(beta,n,p)==p-1 and p%beta:
        assert stripped%p==0
        assert p<=beta**D*M**q*2**J
        return True
    return False

@lru_cache(None)
def prime_tree(p,beta):
    f=s.factorint(p+1)
    h=f.pop(beta,0); w=f.pop(7-beta,0)
    if any(k!=1 for k in f.values()): raise ValueError('non-squarefree')
    return h,w,tuple(prime_tree(int(c),beta) for c in sorted(f))

def distinct_labels(t,beta):
    ls=[label(t,beta)]
    for u in t[2]: ls.extend(distinct_labels(u,beta))
    return ls

def synthetic(beta,depth):
    ch=tuple(synthetic(beta,depth-1) for _ in range(rng.randrange(3))) if depth else ()
    if beta==2:
        w=rng.randrange(3); h=rng.randrange(1 if w or ch else 2,5)
    else:
        h=rng.randrange(5); w=rng.randrange(1,4)
    return h,w,ch

counts={'synthetic_trees':0,'synthetic_resultants':0,'local_prime_trees':0,'local_resultants':0,'source_divisibilities':0,'max_local_vertices':0,'reserve_savings_checks':0}
for beta in (2,5):
    for _ in range(100):
        t=synthetic(beta,3); R=reserves(t,beta)
        counts['synthetic_trees']+=1
        for q in (1,2,3,5,7):
            check(t,beta,rng.randrange(2,32),q,R)
            counts['synthetic_resultants']+=1
    for p0 in s.primerange(3,2000):
        p=int(p0)
        if p in (2,5): continue
        order=int(s.n_order(beta,p))
        if order%2 or order>240: continue
        n=order//2
        try: t=prime_tree(p,beta)
        except ValueError: continue
        ls=distinct_labels(t,beta)
        if len(ls)!=len(set(ls)): continue
        if prod(v+1 for v in ls)>=2*prod(ls): continue
        R=reserves(t,beta)
        counts['local_prime_trees']+=1
        counts['max_local_vertices']=max(counts['max_local_vertices'],len(ls))
        for q in (1,2,3,4,5,7,11):
            assert check(t,beta,n,q,R)
            counts['local_resultants']+=1
            counts['source_divisibilities']+=1
# Long pure chains, synthetic only; path reserve construction saves many rows.
for length in (8,16,32,64,128):
    t=(2,0,())
    for _ in range(length-1): t=(1,0,(t,))
    R=reserves(t,2)
    assert sum(R.values())<=2+(length-1).bit_length()<length
    counts['reserve_savings_checks']+=1
print(json.dumps(counts,sort_keys=True))
