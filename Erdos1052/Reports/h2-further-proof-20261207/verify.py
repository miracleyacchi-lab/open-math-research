"""Independent exact verifier: Python standard library only.

No SymPy, factorization oracle, primality oracle, external table, or integer
cutoff is trusted by this verification. Run normally (not with -O).
"""
import json,pathlib,math,functools,hashlib
D=pathlib.Path(__file__).resolve().parent
assert __debug__, 'Run without -O'
raw=(D/'certificates.json').read_bytes();J=json.loads(raw)
C={int(p):c for p,c in J['prime_certificates'].items()}

@functools.lru_cache(None)
def prime(p):
    assert p in C and p>=2,('missing certificate',p)
    c=C[p];method=c['method']
    if method=='trial':
        assert p<=10**7
        assert all(p%d for d in range(2,math.isqrt(p)+1)),('composite trial leaf',p)
    elif method=='proth':
        k,v,w=int(c['k']),c['v'],c['witness']
        assert v>=1 and 0<k<2**v and k%2==1 and p==k*2**v+1
        assert 1<w<p and pow(w,(p-1)//2,p)==p-1,('Proth witness',p)
    elif method=='pocklington':
        F=1;seen=set()
        for qs,v,w in c['rows']:
            q=int(qs)
            assert q<p and q not in seen and isinstance(v,int) and v>=1
            seen.add(q);prime(q);F*=q**v
            assert 1<w<p and pow(w,p-1,p)==1
            assert math.gcd(pow(w,(p-1)//q,p)-1,p)==1
        assert (p-1)%F==0 and F*F>p
    else:raise AssertionError(('unknown method',method))
    return True

for p in C:prime(p)
levels=[];roots=edges=squares=collisions=0
for case in J['cases']:
    r=case['r'];assert isinstance(r,int) and r>=33 and r not in levels
    levels.append(r);known=set();suppliers={}
    for row in case['roots']:
        p=int(row['p']);k=int(row['k']);v=row['v']
        assert p not in (2,5) and p not in known and prime(p)
        assert p==k*2**v+1 and pow(2,1<<r,p)==p-1,('source divisor',r,p)
        known.add(p);suppliers[p]=('source2',);roots+=1
    assert known
    for ps,qs in case['edges']:
        p,q=int(ps),int(qs)
        assert p in known and q not in (2,5) and prime(q)
        assert (p+1)%q==0 and q<p
        # The minimized proof can omit a redundant supplier until the terminal.
        known.add(q);suppliers[q]=('row',str(p));edges+=1
    t=case['terminal'];p,q=int(t['parent']),int(t['q'])
    assert p in known and q not in (2,5) and prime(q)
    if t['type']=='square':
        assert (p+1)%(q*q)==0;squares+=1
    elif t['type']=='collision':
        assert (p+1)%q==0
        kind,*arg=t['previous']
        if kind=='row':
            z=int(arg[0]);assert z in known and z!=p and (z+1)%q==0
        elif kind=='source2':
            assert q in {int(row['p']) for row in case['roots']}
        else:raise AssertionError(('unknown source',kind))
        collisions+=1
    else:raise AssertionError(('unknown terminal',t['type']))

result={'verified':True,'method':'standard-library exact arithmetic',
        'certificate_sha256':hashlib.sha256(raw).hexdigest(),
        'levels':levels,'case_count':len(levels),'root_count':roots,'edge_count':edges,
        'prime_certificates':len(C),'square_terminals':squares,'collision_terminals':collisions,
        'methods':{m:sum(c['method']==m for c in C.values()) for m in ['trial','proth','pocklington']},
        'lean_kernel_checked':False,'full_H2_proved':False}
print(json.dumps(result,indent=2))
