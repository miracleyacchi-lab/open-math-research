"""Independent explicit-set closure / greatest-leaf packing audit.
Rebuilds the previous 1667 low prefixes using the earlier independent verifier,
then recomputes the new upper envelope without importing either new DP.
"""
from fractions import Fraction as F
from math import prod, isqrt
from functools import lru_cache
from contextlib import redirect_stdout
from pathlib import Path
import io, runpy, json, time
D=Path(__file__).parent
with redirect_stdout(io.StringIO()):r=runpy.run_path(str(D/'prior'/'verify.py'))
B,C=r['B'],r['C'];P=r['P'];L=r['L'];fixed=r['fixed'];survivors=r['survivors'];ch=r['ch'];fact=r['fact']
W=F(C+2,C);K=F(2**21+2,2**21+1);T=2-F(1,2**90)
S=r['S']-sum((F(2,p+1) for p in r['leafhigh'] if p<=C),F(0));fixedF=r['fixedF'];assert 0<S<1
primary=json.loads((D/'verification.json').read_text());interval=json.loads((D/'interval.json').read_text());bc=json.loads((D/'beta_certificate.json').read_text())
expected={frozenset(x['low_roots']):x for x in primary['rows']};witnesses={frozenset(x['low_roots']):x for x in interval['rows']}
assert interval['complete'] and expected.keys()==witnesses.keys()
A=frozenset().union(*(L[p] for p in P));high=frozenset(q for q in A if q>B)
# Independent representation: whole descendant sets and terminal leaves (not low-entry masks).
low={p:frozenset(q for q in P[p] if q<=B) for p in P}
weights={p:prod((F(q+1,q) for q in P[p]),start=F(1))*W for p in P}
allstates=0;closed=0;matching=0;unbounded_beta_witnesses=0;peak=F(0)
# Precompute high-only maximum, a separate explicit-set recurrence.
@lru_cache(None)
def highcap(s):
    if not s:return F(1)
    q=max(s)
    return max([highcap(s-{q})]+[weights[p]*highcap(s-L[p]) for p in P if not low[p] and q in L[p] and L[p]<=s])

def witness_check(rs, rr, Ftext, Utext, beta):
    chosen=list(rr);V=set(fixed);used=set()
    for p in chosen:
        assert p in P and not (used&L[p])
        used|=L[p];V|=P[p]
    low_actual={p for p in V if p<=B}
    low_required=set(fixed).union(*(P[p] for p in rs))
    assert low_actual==low_required
    # Check all immediate ordinary supply independently and full rational product.
    allchildren=[q for p in V for q in ch(p)]
    assert len(allchildren)==len(set(allchildren)) and set(allchildren)<=V
    assert V-set(allchildren)==set(chosen)|{3,313}
    f=prod((F(p+1,p) for p in V),start=F(1));upper=f*W**len(chosen)*beta/(1-S)
    assert f==F(Ftext) and upper==F(Utext) and f<2 and upper>=T
    return V

for rs,_,_ in survivors:
    rs=frozenset(rs);req=frozenset().union(*(L[p] for p in rs));low_req=frozenset().union(*(P[p] for p in rs))
    allowed=[]
    for p in P:
        # Test directly that its low intersection is exactly a union of complete selected components.
        x=low[p]
        if not x or not x<=low_req:continue
        complete=frozenset().union(*(P[q] for q in rs if P[q]<=x))
        if complete!=x:continue
        allowed.append(p)
    # Choose greatest low leaf; optional high leaves are packed only after required low leaves.
    by={q:[p for p in allowed if q in L[p]] for q in req}
    @lru_cache(None)
    def best(required,available):
        if not required:return highcap(available)
        q=max(required)
        return max(weights[p]*best(required-L[p],available-L[p]) for p in by[q] if L[p]<=required|available)
    U=fixedF*best(req,high)*K/(1-S)
    allstates+=best.cache_info().currsize;best.cache_clear();peak=max(peak,U)
    if U<T:
        assert rs not in expected;closed+=1;continue
    assert rs in expected and U==F(expected[rs]['U']);matching+=1
    w=witnesses[rs];assert U==F(w['upper'])
    V=witness_check(rs,w['witness_roots'],w['witness_F'],w['witness_upper'],K)
    assert sorted(V)==w['witness_support']
    if w['beta1_survives']:
        witness_check(rs,w['beta1_witness_roots'],w['beta1_witness_F'],w['beta1_witness_upper'],F(1));unbounded_beta_witnesses+=1
    else:
        assert U/K<T
assert closed==primary['excluded']==1009 and matching==primary['remaining']==658
assert peak==F(primary['max_U']) and unbounded_beta_witnesses==657
# Independently check the bounded-beta branch by direct candidate enumeration.
z=bc['rows'][0];rs=frozenset(z['low_roots']);U0=F(expected[rs]['U'])/K
assert U0==F(z['u']) and U0<T
cap=(U0/(T-U0)).__floor__();assert cap==z['beta_cap'] and cap<2**34+1
rows=[]
for k in (20,24):
    for p in range(1+2**(k+1),cap+1,2**(k+1)):
        if p%3!=2:continue
        # Full trial division by the independent prime sieve (p<107 million).
        fs=fact(p);prime=fs==[p]
        if prime:
            # The 2-part of order is k+1 iff 2^((p-1)/2^v * 2^k)!=1 and the next square equals 1.
            odd=p-1
            while odd%2==0:odd//=2
            assert pow(2,odd*(2**k),p)==1
        rows.append((k,p,prime))
assert sorted(rows)==sorted((t['k'],t['p'],t['prime']) for t in z['tested'])
assert len(rows)==bc['candidate_count']
result=dict(status='INDEPENDENT_JOINT_PARENT_CERTIFICATE_ACCEPTED',prior_prefixes=len(survivors),max_envelope_exclusions=closed,all_surviving_maxima_match=matching,witness_checks=matching+unbounded_beta_witnesses,beta1_witnesses=unbounded_beta_witnesses,finite_beta_exclusions=1,remaining=657,beta_cap=cap,beta_candidates=len(rows),beta_primes=sum(v for _,_,v in rows),independent_DP_states=allstates,independent_high_DP_states=highcap.cache_info().currsize)
(D/'independent.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n');print(json.dumps(result,sort_keys=True))
