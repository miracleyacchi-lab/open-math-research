from functools import lru_cache
from math import prod, gcd
import json
import sympy as s
z=s.Symbol('z')

@lru_cache(None)
def tree(p,b):
    f=s.factorint(p+1)
    h=int(f.pop(b,0)); w=int(f.pop(7-b,0))
    if any(k!=1 for k in f.values()): raise ValueError('repeated factor')
    return (p,h,w,tuple(tree(int(r),b) for r in sorted(f)))

def nodes(t):
    yield t
    for c in t[3]: yield from nodes(c)

def encode(t,b,n,q):
    p,h,w,ch=t
    # Reserve at each pure dyadic vertex.
    a=int(b==2 and w==0)
    cc=[encode(c,b,n,q) for c in ch]
    H=h-a+sum(v[0] for v in cc); J,r=divmod(q*H,n)
    assert J>=sum(v[1] for v in cc)
    D=max(r,sum(v[2] for v in cc))
    M=b**a*(7-b)**w*prod(v[3] for v in cc)
    return H,J,D,M

C=dict(sources=0,admitted=0,binary_admitted=0,five_admitted=0,scales=0,groups=0,empty_groups=0,proper_projection_groups=0,prime_power_scale_checks=0,group_norm_checks=0)
for b in (2,5):
    gamma=7-b
    for n in range(1,25):
        C['sources']+=1
        f=s.factorint(b**n+1); cdir=int(f.pop(gamma,0))
        if any(k!=1 for k in f.values()): continue
        try: ts=[tree(int(p),b) for p in sorted(f)]
        except ValueError: continue
        ns=[v for t in ts for v in nodes(t)]; labels=[v[0] for v in ns]
        if len(labels)!=len(set(labels)) or prod(p+1 for p in labels)>=2*prod(labels): continue
        C['admitted']+=1; C['binary_admitted' if b==2 else 'five_admitted']+=1
        for q in range(1,19):
            C['scales']+=1
            g=gcd(n,q); n0=n//g; q0=q//g
            groups=[int(m) for m in s.divisors(2*g) if g%m]
            allQ=[]; allc=[]; allD=[]
            for m in groups:
                d=int(s.totient(m)); ph=s.Poly(s.cyclotomic_poly(m,z),z)
                B=sum(map(abs,map(int,ph.all_coeffs())))
                exact=int(ph.eval(b**n0)); direct=0
                while exact%gamma==0: exact//=gamma; direct+=1
                sel=[t for t in ts if int(s.n_order(pow(b,n0,t[0]),t[0]))==m]
                Q=prod(t[0] for t in sel); assert Q==exact
                assert 2*Q*gamma**direct > b**(n0*d) and Q*gamma**direct < 2*b**(n0*d)
                enc=[encode(t,b,n,q) for t in sel]
                H=sum(x[0] for x in enc); J=sum(x[1] for x in enc); D=sum(x[2] for x in enc); M=prod(x[3] for x in enc)
                assert H<=n0*d+(b==2)
                assert J<=q0*d+(q0//n0 if b==2 else 0)
                assert Q**q<=b**(q0*d*D)*M**(q0*d*q)*B**(J*q)
                C['group_norm_checks']+=1; C['groups']+=1
                C['empty_groups']+=int(not sel); C['proper_projection_groups']+=int(d<g)
                allQ.append(Q); allc.append(direct); allD.append(D)
                if n%q==0 and q%2==1 and q>1 and len(s.factorint(q))==1:
                    ell=int(next(iter(s.factorint(q))))
                    assert B<=ell
                    assert D%q==0
                    C['prime_power_scale_checks']+=1
            assert prod(allQ)==prod(t[0] for t in ts) and sum(allc)==cdir
print(json.dumps(C,sort_keys=True))
