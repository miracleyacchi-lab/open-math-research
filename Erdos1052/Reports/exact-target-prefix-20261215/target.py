import sys, os
from fractions import Fraction as F
from math import prod
from functools import lru_cache
from common import closure_table, log_bounds
B=int(sys.argv[1]) if len(sys.argv)>1 else 1000000
N=int(sys.argv[2]) if len(sys.argv)>2 else 1000000
method=int('--independent' in sys.argv);reverse='--reverse' in sys.argv
def fl(x):return x.numerator//x.denominator
def ce(x):return -fl(-x)
def bounds(x):
    a,b=log_bounds(x)
    return fl(N*a),ce(N*b)
raw=closure_table(B,method)
fixed=set().union(*(raw[r][1] for r in (3,313)))
required=set().union(*(raw[r][1] for r in (103,73,487,127,397,997,1279)))
edges={q:p for p in required|fixed for q in raw[p][0]}
free={p:t for p,(ch,t) in raw.items() if not t&fixed and all(q not in t or s in t for q,s in edges.items())}
leaves=sorted(set().union(*(set(l for l in t if not raw[l][0]) for t in free.values())),reverse=reverse)
ids={l:1<<i for i,l in enumerate(leaves)}
must=sum(ids[l] for l in required if not raw[l][0])
V=F(B+2,B)
w=0
while 5**(w+1)<=B+1:w+=1
S=F(2,B-1)*(2*(w+1)+F(5,4))
if '--tight-tail' in sys.argv:
    # For large newly born leaves, h+w odd and every small prime divisor
    # proves compositeness (p>B>100). Enumerate through B^2 exactly.
    M=B*B
    sieve=bytearray(b'\x01')*1001;sieve[:2]=b'\0\0'
    for q in range(2,32):
        if sieve[q]:sieve[q*q:1001:q]=b'\0'*((1000-q*q)//q+1)
    primes=[q for q in range(2,1001) if sieve[q]]
    v=1;w1=0;ss=F(0);survive=0;tested=0
    while 2*v<=M+1:
        u=2*v;h=1
        while u<=M+1:
            if u>B+1 and (h+w1)%2==1:
                tested+=1
                if all((u-1)%q for q in primes):
                    ss+=F(2,u-2);survive+=1
            h+=1;u*=2
        v*=5;w1+=1
    q=0
    while 5**(q+1)<=M+1:q+=1
    S=ss+F(2,M-1)*(2*(q+1)+F(5,4))
    print('tight tail tested,survive,S upper 1e12:',tested,survive,ce(10**12*S),flush=True)
E=1+F(4,5**33)
Ffixed=prod(F(q+1,q) for q in fixed)
# Lower floors: full actual prefix free log in [s/N,(s+L)/N],
# provided each component has hi-lo<=1, checked below.
L=len(leaves)
T=2/Ffixed
hi=bounds(T)[1]
lo=bounds(T*(1-S)/(E*V**L))[0]-L
# Target floor sum >= lo, <=hi (outward rounding).
opts={i:[] for i in ids.values()}
pd={}
for p,t in free.items():
    m=sum(ids[l] for l in leaves if l in t)
    a=prod(F(q+1,q) for q in t)
    l,u=bounds(a);assert u-l<=1
    pd.setdefault((m,l),[]).append(p)
for m,l in pd:
    for i in opts:
        if i&m:opts[i].append((m,l))
for i in opts:opts[i].sort(key=lambda z:(z[1],z[0]),reverse=True)
full=(1<<L)-1;cap=(1<<(hi+1))-1
@lru_cache(None)
def totals(mask):
    if not mask:return 1
    x=mask&-mask
    result=totals(mask^x) if not x&must else 0
    for m,l in opts[x]:
        if mask&m==m:result|=totals(mask^m)<<l
    return result&cap
Tbits=totals(full)
ts=[s for s in range(max(0,lo),hi+1) if (Tbits>>s)&1]
print('B,N,leaves,raw,free,mask states,target lo,hi,total attainable target sums:',B,N,L,len(raw),len(free),totals.cache_info().currsize,lo,hi,len(ts),flush=True)
if not ts:
    print('EMPTY target: all-size exclusion above X>=33');sys.exit()
# Reconstruct target forest using exact rational products, not merely rounded logs.
# Try all possible options at each step, cap on attempts, pruning by exact interval at end.
# Existence alone is enough for diagnostic.
def witness(mask,s,prefix=()):
    if not mask:
        if s!=0:return None
        actual=Ffixed*prod(prod(F(q+1,q) for q in free[p]) for p in prefix)
        upper=actual*E*V**len(prefix)/(1-S)
        if actual<=2<=upper:return prefix,actual,upper
        return None
    x=mask&-mask
    if not x&must and (totals(mask^x)>>s)&1:
        z=witness(mask^x,s,prefix)
        if z:return z
    for m,l in opts[x]:
        if l<=s and m&mask==m and (totals(mask^m)>>(s-l))&1:
            for p in pd[m,l]:
                z=witness(mask^m,s-l,prefix+(p,))
                if z:return z
    return None
ws=None
safe_a=bounds(T*(1-S))[1]
safe_b=bounds(T)[0]-L
# Prefer the central interval, where ANY reconstruction satisfies the rational
# limit abundance interval even with no credit for extant component tails.
for s in ([] if "--skip-witness" in sys.argv else sorted(ts,key=lambda s: (not(safe_a<=s<=safe_b),abs(2*s-safe_a-safe_b)))):
    ws=witness(full,s)
    if ws:break
if '--skip-witness' not in sys.argv:print('exact necessary total test witness',None if not ws else (sorted(ws[0]),str(ws[1]),str(ws[2])),flush=True)
if ws:print('limit witness E=1:',ws[1]<=2<=ws[1]*V**len(ws[0])/(1-S),flush=True)
if '--witness-only' in sys.argv:sys.exit()
# Exact joint distribution for the integer-rounded model, not independent
# maxima and minima. Cache total bits for membership, and binary bits for a
# specified remaining total.
@lru_cache(maxsize=30000)
def joint(mask,s):
    if not mask:return int(s==0)
    if s<0 or not ((totals(mask)>>s)&1):return 0
    x=mask&-mask
    out=joint(mask^x,s) if not x&must else 0
    for m,l in opts[x]:
        if m&mask==m and l<=s and ((totals(mask^m)>>(s-l))&1):
            z=joint(mask^m,s-l)
            out|=z|(z<<l)
    return out
bits=0
for s in ts:bits|=joint(full,s)
print('joint cache',joint.cache_info(),'binary lower sums',bits.bit_count(),flush=True)
# actual ln R = log F_B + log source corr; apply full tail to binary side.
c3l,c3u=bounds(F(4,3))
J=L+bounds(E*V**L/(1-S))[1]+(c3u-c3l)
segments=[]
while bits:
    k=(bits&-bits).bit_length()-1
    # contiguous ones: exploit low bit under cleared trailing zeros
    z=bits>>k
    length=((z^(z+1)).bit_length()-1)
    end=k+length-1
    bits^=((1<<length)-1)<<k
    left=k+c3l;right=end+c3l+J
    if segments and left<=segments[-1][1]:segments[-1][1]=max(right,segments[-1][1])
    else:segments.append([left,right])
width=sum(b-a for a,b in segments)
print('bands',len(segments),'width',width,'density upper',str(F(width,bounds(F(2))[0])),'J',J,flush=True)
print('ranges',segments,flush=True)
