"""Optional discovery tool (SymPy). Output accepted only by stdlib verifier.
For large source roots use known divisors of 5^(4(q-1))-1, not full factorization.
"""
import sympy as sp
from math import gcd,prod
import json
from pathlib import Path
LIMIT=10**10
cert={}
x=sp.symbols('x')

def source_factors(n,q):
    remaining=n-1; f={}
    def add(p):
        nonlocal remaining
        p=int(p)
        while remaining%p==0:
            remaining//=p;f[p]=f.get(p,0)+1
    for p in (2,5):add(p)
    for d in sp.divisors(4*(q-1)):
        c=int(sp.cyclotomic_poly(d,x).subs(x,5))
        for p in sp.factorint(c,limit=1000000):
            if sp.isprime(p):add(p)
        if prod(p**k for p,k in f.items())**2>n:break
    assert prod(p**k for p,k in f.items())**2>n
    return f

def prove(n,f=None):
    n=int(n)
    if str(n) in cert:return
    if n<=LIMIT:
        cert[str(n)]={'method':'trial_division'};return
    if f is None:
        f={int(p):int(k) for p,k in sp.factorint(n-1,limit=1000000).items() if sp.isprime(p)}
    F=prod(p**k for p,k in f.items()); assert (n-1)%F==0 and F*F>n,(n,f)
    w={}
    for p in sorted(f):
        prove(p)
        for a in range(2,10000):
            if pow(a,n-1,n)==1 and gcd(pow(a,(n-1)//p,n)-1,n)==1:
                w[str(p)]=a;break
        else:raise RuntimeError(('no witness',n,p))
    cert[str(n)]={'method':'pocklington','factors':{str(p):k for p,k in f.items()},'witnesses':w}

roots={str(q):(5**(4*q)+1)//626 for q in (11,31,67)}
for q,n in roots.items():
    prove(n,source_factors(n,int(q)))
child=(roots['11']+1)//2
prove(child,source_factors(child,11))
# Explicit primes in deeper source certificates.
for p in (2953,211,2058554713):prove(p)
Path('prime_certificates.json').write_text(json.dumps({'status':'DISCOVERY_ONLY_VERIFY_INDEPENDENTLY','roots':{q:str(n) for q,n in roots.items()},'q11_child':str(child),'certificates':cert},sort_keys=True,indent=2)+'\n')
print('generated',len(cert),'nodes',sum(r['method']=='pocklington' for r in cert.values()),'Pocklington')
