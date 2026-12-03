"""Independent verification: scan integers/multipliers and enumerate subsets.
Does not import audit.py. The universal bound is proved in README.md.
"""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt,prod
from pathlib import Path
import json
j=json.loads(Path('verification.json').read_text())
def prime(n):return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def strip(n,p):
    a=0
    while n%p==0:n//=p;a+=1
    return n,a
# Independent enumeration of smooth terminal primes by scanning all labels.
ps=[]
for p in range(7,100001,2):
    z,h=strip(p+1,2);z,t=strip(z,5)
    if z==1 and t and (h+t)%2 and prime(p):ps.append(p)
assert ps==j['low_mixed_primes']
rows=[(7,7,125,{13}),(7,13,233,{103}),(31,31,619,{61}),(31,61,1219,{487}),(31,487,9739,set()),(127,127,2539,set()),(19,19,151,{37}),(19,37,739,{73}),(19,73,1459,set()),(199,199,1591,{397}),(199,397,7939,set()),(499,499,3991,{997}),(499,997,7975,{1993}),(79,79,631,{157}),(79,157,1255,{313})]
N=0
for leaf,p,L,excluded in rows:
    assert 2*(leaf+2)*p-1>=L
    for m in range(2,(L//p)+2,2):
        q=m*p-1
        if q>=L:continue
        z,h=strip(m,2);z,t=strip(z,5)
        if z==1 and (h+t)%2:
            assert q in excluded or not prime(q)
            N+=1
assert N==j['low_multiplier_checks']
C={int(p):F(v) for p,v in j['path_caps'].items()};U=C[7]*C[31]*C[127]*F(3072,3071);assert U==F(j['pure_path_upper'])
# Independent finite rectangle plus two disjoint geometric tails.
B=100000;H=17;T=8
assert 2**(H+1)*5>B+1 and 2*5**(T+1)>B+1
S=F(0)
for h in range(1,H+1):
    for t in range(1,T+1):
        if (h+t)%2 and 2**h*5**t>B+1:S+=F(2,2**h*5**t)
    t=T+1
    if (h+t)%2==0:t+=1
    S+=F(2,2**h*5**t)*F(25,24)
for h in (H+1,H+2):
    t=1 if h%2==0 else 2
    S+=F(2,2**h*5**t)*F(25,24)*F(4,3)
assert S==F(j['mixed_tail'])
R=lambda a:F(2**(a+1),2**a+1)*F(5**41,5**41+1)
result={}
for name,base,pool in [('odd_e',F(4,3),ps),('high_dyadic_e4',F(4,3)*F(320,313)*F(2097154,2097153),[p for p in ps if p!=79])]:
    weights={p:C.get(p,F(p+1,p-1)) for p in pool}
    pref=base*U/(1-S); survivors=[];checked=0;maxima=[]
    for m in range(len(pool)+1):
        mx=F(0)
        for ss in combinations(pool,m):
            upper=pref*prod(weights[p] for p in ss);mx=max(mx,upper);checked+=1
            if upper>=R(14):survivors.append(ss)
        maxima.append(mx)
        assert mx==F(j['branches'][name]['caps'][m]['upper'])
    assert len(survivors)==j['branches'][name]['relaxed_survivor_count']
    assert sorted(set.intersection(*map(set,survivors)))==j['branches'][name]['common_leaves']
    assert min(map(len,survivors))==j['branches'][name]['minimum_low_leaves']
    result[name]={'subsets_checked':checked,'all_maxima_match':True,'survivors_match':True}
assert F(j['branches']['odd_e']['caps'][4]['upper'])<R(11)
assert F(j['branches']['high_dyadic_e4']['caps'][3]['upper'])<R(10)
# Previous bound on the separate path beginning at 3 gives an improved pure-leaf cap.
V=U*F(9440,6321);assert V<R(7)
print(json.dumps({'status':'INDEPENDENT_LEAST_LEAF_CAPS_ACCEPTED','parent_checks':N,'tail_match':True,'pure_leaf_cap_using_prior_C3':6,'branches':result},indent=2,sort_keys=True))
