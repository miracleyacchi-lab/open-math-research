from itertools import combinations_with_replacement
from math import prod
import json,random

def val(t):
    s,h,w=t
    return s*2**h*5**w

def total(ts): return sum(map(val,ts))
def cap(L,K,D): return (L+1)*((L+2)*D*5**K).bit_length()
def cap4(L,K):
    B=((L*L+L+2)*6*5**(2*K)).bit_length()
    return 2**(2*L+1)*(B+1)-B

def expand(a,b):
    return [(s*t,h+i,w+j) for s,h,w in a for t,i,j in b]

def factors(n):
    out=[];p=2
    while p*p<=n:
        while n%p==0: out.append(p);n//=p
        p+=1
    if n>1:out.append(n)
    return out

def v(n,p):return factors(n).count(p)

# Exhaustive signed smooth sums with length at most two in a small alphabet.
terms=[(s,h,w) for s in (-1,1) for h in range(7) for w in range(3)]
values={}
for k in (1,2):
    for ts in combinations_with_replacement(terms,k):
        z=total(ts)
        if z>0:values.setdefault(z,ts)
linear=[];marker=[];pairs=0
for z,ts in sorted(values.items()):
    for D in (3,5):
        q=D*z-1
        if q>1 and q&(q-1)==0:
            a=q.bit_length()-1
            assert a<=cap(len(ts),max(t[2] for t in ts),D)
            linear.append([D,a,z])
for j,js in sorted(values.items()):
    p=6*j-1
    if p%4!=1:continue
    for r,rs in sorted(values.items()):
        pairs+=1;q=p*r-1
        if q>1 and q&(q-1)==0:
            a=q.bit_length()-1
            if a%4==0:
                assert a<=cap4(max(len(js),len(rs)),max(t[2] for t in js+rs))
                marker.append([a,j,r])
# Exact cut identities with signed negative/positive low sums and arbitrary large heights.
rng=random.Random(1052);cuts=0;marker_residue=0
for _ in range(12000):
    L=rng.randint(1,6);K=rng.randint(0,4);b=rng.randint(1,12)
    N=L*L+L+2;C=6*5**(2*K);B=(N*C).bit_length();H=2*b+B+1
    def sample():
        return [(rng.choice((-1,1)),rng.choice((rng.randint(0,b),rng.randint(H,H+7))),rng.randint(0,K)) for i in range(L)]
    js,rs=sample(),sample();j,r=total(js),total(rs)
    j0=total([t for t in js if t[1]<=b]);r0=total([t for t in rs if t[1]<=b])
    low=(6*j0-1)*r0-1;full=(6*j-1)*r-1
    assert (full-low)%2**H==0 and abs(low)<2**H
    if (6*j-1)%4==1:
        assert (6*j0-1)%4==1 and low!=0
        marker_residue+=1
    cuts+=1
# Genuine known exact balances with a,e positive; expansion uses actual sources.
controls=[]
for a,e,P in [(2,1,[3]),(6,1,[3,7,13]),(18,4,[3,7,11,13,19,37,79,109,157,313])]:
    A=2**a+1;E=5**e+1
    assert A*E*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
    assert all(factors(p)==[p] for p in P)
    ordinary=lambda n:[p for p in factors(n) if p not in (2,5)]
    assert sorted(ordinary(A)+ordinary(E)+[q for p in P for q in ordinary(p+1)])==P
    def tree(p):
        ts=[(1,v(p+1,2),v(p+1,5))];desc={p}
        for q in ordinary(p+1):
            qs,S=tree(q);assert not desc&S;desc|=S;ts=expand(ts,qs)
        ts.append((-1,0,0));assert total(ts)==p
        return ts,desc
    ts=[(1,0,v(A,5)-1)];ds=set()
    for p in ordinary(A):
        q,S=tree(p);assert not ds&S;ds|=S;ts=expand(ts,q)
    X=v(A,5)+sum(v(p+1,5) for p in ds)
    assert total(ts)==A//5 and max(t[2] for t in ts)<=X
    assert a<=cap(len(ts),X,5)
    controls.append({'a':a,'e':e,'X':X,'terms':len(ts),'max_w':max(t[2] for t in ts)})
print(json.dumps({'positive_values':len(values),'linear_hits':linear,'marker_pairs':pairs,'marker_hits':marker,'wide_cut_checks':cuts,'marker_residue_checks':marker_residue,'known_balances':controls},sort_keys=True,indent=2))
