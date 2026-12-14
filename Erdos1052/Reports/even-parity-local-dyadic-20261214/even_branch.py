from array import array
from collections import defaultdict
from fractions import Fraction as F
from math import isqrt,prod
B=10**6
spf=array('I',range(B+2))
for p in range(2,isqrt(B+1)+1):
    if spf[p]==p:
        for q in range(p*p,B+2,p):
            if spf[q]==q:spf[q]=p

def factors(n):
    a=[]
    while n>1:
        p=spf[n];a.append(p);n//=p
    return a
P=[p for p in range(7,B+1,6) if spf[p]==p]
Pset=set(P)
S=F(4,3)*F(25,24)*F(11,10); L=[]
for h in range(1,(B+1).bit_length()+1):
    x=2**h;w=0
    while x<=B+1:
        if (h+w)%2:
            S-=F(2,x)
            if x-1 in Pset:L.append(x-1)
        x*=5;w+=1
L.sort(); assert S==F(12124939,921600000000)
T=F(B+2,B); scale=(1+F(1,2**20))*(1+F(1,5**41))/(1-S)
def up9(x):return (x.numerator*10**9+x.denominator-1)//x.denominator
# Generic upper bound when 13 root, with all good primes on other paths.
# No recursive rejection here: a good prime may have s as descendant.
Gp=defaultdict(list)
for q in P:
    for p in set(factors(q+1)):
        if p in Pset:Gp[p].append(q)
U={}
for p in reversed(P):
    b=F(1) if p==13 else U[13] if p==7 else max([T]+[U[q] for q in Gp[p] if q!=13 and (q+1)//p%7])
    U[p]=F(p+1,p)*b
C=scale*F(4,3)*prod(U[p] for p in L)
assert C<2
cap=(2+C)/(2-C); cap=cap.numerator//cap.denominator
assert cap==223
print('root13 generic cap',up9(C),'s<=',cap,flush=True)
cs=[s for s in range(11,cap+1,6) if spf[s]==s and (s+1)%9]
print('candidates',cs,flush=True)

def forest(s=None):
    V=sorted(P+([3,s] if s is not None else []));D={};children={};parents=defaultdict(list)
    for q in V:
        fs=[p for p in factors(q+1) if p not in (2,5)]
        if len(set(fs))!=len(fs) or any(p not in D for p in fs):continue
        sd={}
        for p in fs:
            if p in sd or sd.keys()&D[p].keys():break
            sd[p]=q;sd.update(D[p])
        else:D[q]=sd;children[q]=fs
    for q,fs in children.items():
        for p in fs:parents[p].append(q)
    V=sorted(D);leaves=[p for p in V if not children[p]]
    def bound(M,roots=(),forbid=(),omit=None):
        roots=set(roots);own={q:p for p,q in M.items()};sup=M.copy()
        if len(own)!=len(M):return F(0)
        for q in set(M.values())|roots:
            if q not in D:return F(0)
            for p,r in D[q].items():
                if sup.get(p,r)!=r:return F(0)
                sup[p]=r
        if roots&sup.keys():return F(0)
        good={q for q in V if not roots&D[q].keys() and all(sup.get(p,r)==r for p,r in D[q].items())}
        U={}
        for p in reversed(V):
            if p in roots:b=F(1)
            elif p in M:b=U[M[p]]
            else:b=max([T]+[U[q] for q in parents[p] if q in good and own.get(q,p)==p and (p,q) not in forbid])
            U[p]=F(p+1,p)*b
        return scale*prod(U[p] for p in leaves if p!=omit)*(F(4,3) if s is None else 1)
    return bound,D,parents,leaves
remaining_s=[]
for s in cs:
    bound,D,_,_=forest(s)
    c=bound({3:s,7:13},[13]); print('s',s,'bound',up9(c), 'excluded' if c<2 else 'remaining',flush=True)
    if c>=2:remaining_s.append(s)
assert remaining_s==[11,23,29,47,59]
bound,D,_,_=forest(41)
c=bound({3:41},[41]); assert 0<c<2
assert pow(2,10,41)==40 and pow(2,20,41)==1
assert pow(5,2,13)==12 and pow(5,4,313)==312 and pow(2,6,13)==12
print('41 true root bound',up9(c),flush=True)
# high-dyadic a: root s is the unique 2 mod 3 ordinary prime, s>=2^21+1.
# choose 3 as the selected child of s; the path is exactly (3,s).
high=1+F(1,2**21+1)
bound,D,parents,leaves=forest()
M={}
for p,q in [(7,13),(19,37),(31,61),(79,157),(199,397),(13,103),(37,73),(157,313)]:
    c=high*bound(M,forbid=[(p,q)]); assert 0<c<2
    print('high forced edge',p,q,up9(c),flush=True);M[p]=q
for p,q in [(61,487),(499,997)]:
    c=high*bound(M,[313],[(p,q)]);assert 0<c<2
    print('high 313 root edge',p,q,up9(c),flush=True);M[p]=q
print('high oddleaf1279 exclusion',up9(high*bound(M,[313],omit=1279)))
assert high*bound(M,[313],omit=1279)<2

def order(b,p):
    d=p-1
    for q in set(factors(d)):
        while d%q==0 and pow(b,d//q,p)==1:d//=q
    assert pow(b,d,p)==1
    return d

def divisors(d):
    ds=[1];fs=factors(d)
    for p in set(fs):ds=[r*p**j for r in ds for j in range(fs.count(p)+1)]
    return ds
G=defaultdict(list)
for q in range(7,B+1,2):
    if spf[q]!=q:continue
    k=q-1;z=pow(5,k//(k&-k),q)
    if pow(z,8,q)==1 and pow(z,4,q)!=1:
        d=order(5,q)//8;assert d%2 and pow(5,4*d,q)==q-1;G[d].append(q)
remaining=[]
for d,qs in sorted(G.items()):
    if any(d%p==0 for p in (3,5,7,11497,18013,11071)):continue
    roots={313}|{q for k in divisors(d) for q in G.get(k,[])}
    c=high*bound(M,roots)
    if c>=2:remaining.extend((q,d,up9(c)) for q in qs if q!=313)
print('high branch remaining',remaining,flush=True)
assert [(q,d) for q,d,c in remaining]==[(934393,38933)]
q=10534646873
assert all(q%d for d in range(2,isqrt(q)+1)) and q%3==2 and pow(5,4*38933,q)==q-1
print('high branch large witness',q,'PASS',flush=True)
