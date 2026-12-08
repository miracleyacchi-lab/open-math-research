"""Pure integer replay of the relaxed mixed-forest counterexample."""
from fractions import Fraction as F
from math import prod,gcd
from pathlib import Path
import json
D=json.loads(Path(__file__).with_name('prime_certificate.json').read_text())
S=set(D['vertices']);cert={int(k):v for k,v in D['certificates'].items()}
proved=set()
for p,(a,fs) in sorted(cert.items()):
    if p==2:
        assert a==1 and fs==[]
    else:
        assert p>2 and 1<a<p and all(q in proved and k>=1 for q,k in fs)
        assert len(set(q for q,k in fs))==len(fs)
        assert prod(q**k for q,k in fs)==p-1
        assert pow(a,p-1,p)==1
        assert all(gcd(pow(a,(p-1)//q,p)-1,p)==1 for q,k in fs)
    proved.add(p)
assert S<=proved and 2 not in S and 5 not in S and 3 in S
assert all(p==3 or p%3==1 for p in S)
children=set();H=W=0
for p in sorted(S):
    n=p+1;h=w=0
    while n%2==0:n//=2;h+=1
    while n%5==0:n//=5;w+=1
    H+=h;W+=w
    for q in sorted(S):
        if n%q==0:
            assert q<p and q not in children
            children.add(q);n//=q
    assert n==1
R=S-children;assert 3 in R
c=1;a=H;e=W+c
assert a==122 and e==79
assert (2**a+1)%5==0 and (2**a+1)%25!=0
assert e>=41 and e%6==1 and e%8!=0
assert all(e%(2*d)!=d for d in [5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38])
assert a%6 not in [3,5] and a%10!=5 and a%14!=7
assert all(a%2**(r+1)!=2**r for r in [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32])
assert all(e%p!=0 for p in [11497,18013,11071])
f=prod(F(p+1,p) for p in S);gap=2-f
assert f==F(2**H*5**W,prod(R))
assert 0<gap<F(1,2**47) and gap>F(1,2**48)
# Explicit disproof of genuine two-source equality, not an H2 witness.
exact=F(2,1)/((1+F(1,2**a))*(1+F(1,5**e)))
assert f<exact
nonroots=[p for p in sorted(R) if (pow(2,a,p)!=p-1 and pow(5,e,p)!=p-1)]
assert nonroots
print(json.dumps({'status':'PASS_RELAXED_ONLY','vertices':len(S),'prime_certificate_nodes':len(proved),'roots':sorted(R),'a':a,'e':e,'c':c,'gap':str(gap),'gap_between':['2^-48','2^-47'],'failed_source_root_count':len(nonroots),'failed_source_roots':nonroots,'exact_balance':False},indent=2))
