"""Conditional global upper bounds for all 77 branches of the previous 68-prefix.
Only integer arithmetic and Fraction are used for proof decisions.
Run from anywhere with the preceding result.json as the first argument.
"""
from fractions import Fraction as F
from math import prod, isqrt, gcd
from functools import lru_cache
import json, sys
from pathlib import Path
J=json.loads(Path(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('prior_result.json')).read_text())
S=set(J['prefix']); front=set(J['frontier']); L=J['lower_cutoff']
M=500_000_000_000; SCALE=10**40; U=96; V=48

def primes_to(n):
    s=bytearray(b'\1')*(n+1);s[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if s[p]:s[p*p::p]=b'\0'*((n-p*p)//p+1)
    return [i for i in range(2,n+1) if s[i]]
ps=primes_to(isqrt(M)); small=[p for p in ps if p<=10000]
@lru_cache(None)
def prime(n):
    assert n<=M
    return n>=2 and all(n%q for q in ps if q*q<=n)

def factors(n):
    out={}
    for p in ps:
        if p*p>n:break
        while n%p==0:out[p]=out.get(p,0)+1;n//=p
    if n>1:out[n]=out.get(n,0)+1
    return out
owned={3}; A=0; E=1
for p in sorted(S):
    assert prime(p) and (p==3 or p%6==1)
    ff=factors(p+1); A+=ff.get(2,0);E+=ff.get(5,0)
    for q,v in ff.items():
        if q in (2,5):continue
        assert q in S and q not in owned and v==1
        owned.add(q)
assert S-owned==front and A==J['a_weight'] and E==J['e_weight']
B=prod(F(p+1,p) for p in S);assert L==int(B/(2-B))
assert 2*min(front)*(L+1)>M+1

# All possible first outside vertices <= M, given the original prefix.
smooth=[]
for u in range(1,M.bit_length()+1):
    v=0
    while (m:=2**u*5**v)<=M+1:
        if (u+v)%2:smooth.append((m,u,v))
        v+=1
smooth.sort()
rows=[]
def visit(i,d,Q):
    for m,u,v in smooth:
        p=m*d-1
        if p>M:break
        if p>L and prime(p):rows.append((p,u,v,Q))
    for k in range(i,len(FR)):
        q=FR[k]
        if 2*d*q>M+1:break
        visit(k+1,d*q,Q+(q,))
FR=sorted(front);visit(0,1,());rows.sort()
assert sum(p<=J['M'] for p,*_ in rows)==J['prime_rows']
assert [r[0] for r in rows if r[0]<=J['R']]==[b['p'] for b in J['branches']]

# Every other ordinary child of a successor of an outside vertex is at
# least min(front).  A smaller child in S is already owned.  Thus for
# c < 2*min(front), the multiplier c in cp-1 is 2,5-smooth.
C=2*min(front)
mults=[m for m,u,v in smooth if m<C]
# All arithmetic tests below are compositeness certificates, not probable
# primality tests; retaining a composite just weakens the bound.
@lru_cache(None)
def lower_multiplier(p):
    for c in mults:
        n=c*p-1
        if all(n%q or n==q for q in small):return c
    return C
@lru_cache(None)
def one_step(p):
    c=lower_multiplier(p)
    return F(p+1,p)*F(c*p,c*p-2)
@lru_cache(None)
def path(p):
    # Either the chain stops, the next multiplier is >= C, or one of the
    # explicitly retained smooth multipliers. Bound its remaining chain
    # by the one-step version; compare to unconditional telescoping to prune.
    z=F(C*p,C*p-2)
    for c in mults:
        if F(c*p,c*p-2)<=z:break
        s=c*p-1
        if all(s%q or s==q for q in small):z=max(z,one_step(s))
    return F(p+1,p)*z

def up(x):return F(-(-x.numerator*SCALE//x.denominator),SCALE)
tail=[]
for v in range(V+1):
    for u in range(1,U+1):
        p=2**u*5**v-1
        if p<=L or (u+v)%2==0 or (v>0 and gcd(u,v)>1) or (v==0 and not prime(u)):continue
        if any(p%q==0 for q in small):continue
        tail.append((p,up(path(p)-1)))
rem=up(3*(F(5,4*2**U)+F(1,4*5**V)))

def packing(FS,candidates,N):
    FS=set(FS);t={q:F(M+2,M) if N<M else F(N+2,N) for q in FS};multi={}
    for p,u,v,Q in candidates:
        if p<=N or not Q or not set(Q)<=FS:continue
        w=path(p)
        if len(Q)==1:t[Q[0]]=max(t[Q[0]],w)
        else:multi[Q]=max(multi.get(Q,F(1)),w)
    boosts=[(frozenset(C),w/prod(t[q] for q in C)) for C,w in sorted(multi.items()) if w>prod(t[q] for q in C)]
    @lru_cache(None)
    def best(i,used):
        if i==len(boosts):return F(1)
        C,w=boosts[i];z=best(i+1,used)
        if not C&used:z=max(z,w*best(i+1,used|C))
        return z
    return prod(t.values())*best(0,frozenset())

def bound(B,FS,candidates,N,a,e):
    a+=(2-a)%4;e=max(e,41);e+=(1-e)%2
    W=packing(FS,candidates,N)
    T=sum((w for p,w in tail if p>N),rem);assert 0<=T<1
    return B*W/(1-T)*(1+F(1,2**a))*(1+F(1,5**e))


K=json.loads(Path(__file__).with_name('owner_result.json').read_text())
# Focus on the largest first-prime cases; leave other branches untouched.
TARGET=[r for r in K['remaining'] if r>=2_900_000_000]
LIMIT=1200; DEPTH=10
stats={'nodes':0,'bound_closed':0,'overfull':0,'branch_closed':0,'window':0,'budget':0,'depth':0}
@lru_cache(None)
def added_rows(s):
    assert 2*s*min(front)>M+1
    return tuple((p,u,v,(s,)) for m,u,v in smooth if (p:=m*s-1)<=M and prime(p))

def visit(B,FS,R,N,a,e,path):
    if stats['nodes']>=LIMIT:
        stats['budget']+=1;return dict(path=path,status='budget')
    stats['nodes']+=1
    if B>=2:
        stats['overfull']+=1;return dict(path=path,status='overfull')
    N=max(N,int(B/(2-B)))
    U0=bound(B,FS,R,N,a,e)
    if U0<2:
        stats['bound_closed']+=1;return dict(path=path,status='bound',N=N,upper=str(U0))
    if len(path)>=DEPTH:
        stats['depth']+=1;return dict(path=path,status='depth',N=N)
    if bound(B,FS,R,M,a,e)>=2:
        stats['window']+=1;return dict(path=path,status='window',N=N)
    opts=sorted((p,u,v,Q) for p,u,v,Q in R if N<p<=M and set(Q)<=FS)
    # Find first candidate threshold at which a global contradiction applies.
    # If no such candidate exists, M is sufficient; all candidates are retained.
    l,h=-1,len(opts)
    while h-l>1:
        mid=(l+h)//2
        if bound(B,FS,R,opts[mid][0],a,e)<2:h=mid
        else:l=mid
    hi=opts[h][0] if h<len(opts) else M
    U=bound(B,FS,R,hi,a,e);assert U<2
    children=[]
    for p,u,v,Q in opts[:h+1]:
        child=visit(B*F(p+1,p),FS-set(Q)|{p},R+list(added_rows(p)),p,a+u,e+v,path+[p]);children.append(child)
    closed=all(c['status'] in ('bound','overfull','closed') for c in children)
    if closed:stats['branch_closed']+=1
    return dict(path=path,status='closed' if closed else 'open',N=N,cutoff=hi,cutoff_upper=str(U),children=children)
roots=[]
for r,u,v,Q in rows:
    if r in TARGET:
        roots.append(visit(B*F(r+1,r),front-set(Q)|{r},rows+list(added_rows(r)),r,A+u,E+v,[r]))
print(json.dumps(dict(stats=stats,targets=TARGET,roots=roots),indent=2))
