"""Diagnostic discovery; the separate verify.py will check every claimed fact.

Small trial factors are enough for many closure obstructions. Unresolved
cofactors are never used to infer absence or primality.
"""
import json, math, pathlib, collections, sys
import sympy as sp

D = pathlib.Path(__file__).resolve().parent
INPUT = json.loads((D/'fermat_inputs.json').read_text())
PRIMES = list(sp.primerange(2, 200001))
CERT = {2: {'method': 'trial'}}
EXTRA={}
if (D/'refinement_diagnostics.json').exists():
    for row in json.loads((D/'refinement_diagnostics.json').read_text()):
        EXTRA[int(row['parent'])+1]=row['factors']

def certificate(n):
    n = int(n)
    if n in CERT: return True
    if n < 2 or not sp.isprime(n): return False
    if n <= 10**7:
        CERT[n] = {'method': 'trial'}
        return True
    z=n-1; v=0
    while z%2==0: v+=1; z//=2
    if z < 2**v:
        for b in range(2,300):
            if pow(b,(n-1)//2,n)==n-1:
                CERT[n]={'method':'proth','k':str(z),'v':v,'witness':b}
                return True
    if n.bit_length()>120: return False
    fs=sp.factorint(n-1,limit=10000)
    rows=[]; F=1
    for q,t in sorted(fs.items(),reverse=True):
        q=int(q);t=int(t)
        if not certificate(q): continue
        for b in range(2,300):
            if pow(b,n-1,n)==1 and math.gcd(pow(b,(n-1)//q,n)-1,n)==1:
                rows.append([str(q),t,b]);F*=q**t;break
        if F*F>n:
            CERT[n]={'method':'pocklington','rows':rows}
            return True
    return False

def small_factors(n):
    fs={};z=n
    for q in PRIMES:
        if q*q>z: break
        if z%q: continue
        t=0
        while z%q==0: t+=1;z//=q
        fs[int(q)]=t
    if z>1 and certificate(z): fs[int(z)]=1
    for qs,t in EXTRA.get(n,{}).items():
        if qs.isdecimal():
            q=int(qs)
            if q>1 and n%(q**t)==0 and certificate(q):
                v=0;y=n
                while y%q==0: v+=1;y//=q
                fs[q]=v
    return fs,z

def case_for(r, roots, seeds=()):
    rootset=set(roots)
    supplied={p:('source2',) for p in roots}
    paths={p:[] for p in roots}
    queue=collections.deque(roots)
    for p in seeds:
        if p in supplied:
            return {'roots':[str(x) for x in roots], 'edges':[],
                    'terminal':{'type':'source_overlap','q':str(p)}, 'seeds':list(seeds)}
        supplied[p]=('source5',)
        paths[p]=[];queue.append(p)
    edges=[]; scanned=[]
    while queue:
        p=queue.popleft();scanned.append(p)
        fs,residual=small_factors(p+1)
        for q,t in sorted(fs.items()):
            if q in (2,5): continue
            assert certificate(q)
            if t>=2:
                return {'roots':[str(x) for x in roots], 'edges':edges,
                        'terminal':{'type':'square','parent':str(p),'q':str(q)}, 'seeds':list(seeds)}
            if q in supplied:
                old=supplied[q]
                return {'roots':[str(x) for x in roots], 'edges':edges,
                        'terminal':{'type':'collision','parent':str(p),'q':str(q),'previous':old}, 'seeds':list(seeds)}
            supplied[q]=('row',str(p))
            edges.append([str(p),str(q)])
            paths[q]=paths[p]+[p];queue.append(q)
    return {'roots':[str(x) for x in roots], 'edges':edges,
            'terminal':None,'seeds':list(seeds),'scanned':len(scanned),
            'small_closure':[str(x) for x in sorted(supplied)]}

byr=collections.defaultdict(list)
for row in INPUT['rows']:
    r,k,v=row['r'],int(row['k']),row['n'];p=k*2**v+1
    if not certificate(p): raise RuntimeError(('root primality unresolved',r,k,v))
    if pow(2,2**r,p)!=p-1: raise RuntimeError(('root divisibility fail',r,k,v))
    byr[r].append(p)

results=[]
for r,roots in sorted(byr.items()):
    raw=case_for(r,sorted(roots))
    item={'r':r,'all_E':raw}
    if raw['terminal'] is None:
        item['even_e_2mod4']=case_for(r,sorted(roots),(13,))
        item['even_e_4mod8']=case_for(r,sorted(roots),(313,))
    results.append(item)
    print(r,raw['terminal'] and raw['terminal']['type'],
          ['even_e_'+x for x in ('2mod4','4mod8') if item.get('even_e_'+x,{}).get('terminal')],flush=True)
    (D/'discovery.json').write_text(json.dumps({'scope':INPUT['scope'],'results':results,'prime_certificates':{str(p):c for p,c in sorted(CERT.items())}},indent=2)+'\n')

