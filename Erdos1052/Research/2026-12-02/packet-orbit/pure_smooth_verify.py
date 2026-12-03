"""Complete high-dyadic pure-five, P+(u)<=97 exclusion.
Standard library only; checks recursive Pocklington certificates, exact divisibility,
and exact power comparisons. No probable-prime assertions used.
"""
from fractions import Fraction as F
from pathlib import Path
from math import gcd,isqrt,prod
import json

bundle=json.loads(Path('prime_certificates.json').read_text())
certs=bundle['certificates']; checked=set(); active=set(); witness_tests=0

def prime(n):
    global witness_tests
    assert n>=2
    if n in checked:return
    assert n not in active;active.add(n)
    c=certs[str(n)]
    if c['method']=='trial_division':
        assert n<=10**10 and all(n%d for d in range(2,isqrt(n)+1))
    else:
        assert c['method']=='pocklington'
        f={int(p):int(k) for p,k in c['factors'].items()}
        assert f and all(2<=p<n and k>=1 for p,k in f.items())
        A=prod(p**k for p,k in f.items())
        assert (n-1)%A==0 and A*A>n
        assert set(c['witnesses'])=={str(p) for p in f}
        for p in f:
            prime(p)
            z=int(c['witnesses'][str(p)]);assert 1<z<n
            assert pow(z,n-1,n)==1
            assert gcd(pow(z,(n-1)//p,n)-1,n)==1
            witness_tests+=1
    active.remove(n);checked.add(n)

for n in certs:prime(int(n))
Q={q:(5**(4*q)+1)//626 for q in range(3,98,2) if all(q%d for d in range(2,isqrt(q)+1))}
assert all(626*v==5**(4*q)+1 for q,v in Q.items())
# Graham leaf-chain bound for a 3-free pure forest, even allowing all odd h>=7.
U=F(4,3)*F(16,15)/(1-F(1,48));assert U==F(1024,705)
assert U**50<2**27
# 3,5,7 excluded by H2 e % (2d) != d at d=12,20,28, because e=4u,u odd.
low={3,5,7}
# Each list consists of proved prime roots/children followed by an odd 5-free
# divisor congruent 2 mod 3; the final divisor need not be prime.
chains={
  11:[Q[11],(Q[11]+1)//2,170398682912111],
  17:[137],
  31:[Q[31],1949],
  41:[2953,211,53],
  53:[24452081],
  59:[1889],
  67:[Q[67],83],
  73:[38907833],
  83:[2058554713,4157],
  97:[8761354357601],
}
rows=[]
for q,v in Q.items():
    if q in low:
        rows.append({'q':q,'reason':'parent H2 excludes 4*q odd multiples'});continue
    c=F(1<<v.bit_length(),v)
    assert 1<c<2
    if c**50>=2**27:
        rows.append({'q':q,'reason':'pure packet ratio >= 2^(27/50) > all-pure 3-free envelope'});continue
    path=chains[q];assert v%path[0]==0
    for p,r in zip(path,path[1:]):
        prime(p);assert r>1 and (p+1)%r==0
    d=path[-1];assert d>1 and gcd(d,10)==1 and d%3==2
    rows.append({'q':q,'reason':'forced ordinary prime 2 mod3 supplies 3 to D5','chain':[str(p) for p in path]})
assert set(chains)=={r['q'] for r in rows if 'chain' in r}
print(json.dumps({'status':'PURE_FIVE_97_SMOOTH_BRANCH_EXCLUDED','rows':rows,'primality_nodes':len(checked),'pocklington_witness_checks':witness_tests,'ratio_exclusions':sum('ratio' in r['reason'] for r in rows),'closure_exclusions':len(chains),'parent_exclusions':len(low)},sort_keys=True,indent=2))
