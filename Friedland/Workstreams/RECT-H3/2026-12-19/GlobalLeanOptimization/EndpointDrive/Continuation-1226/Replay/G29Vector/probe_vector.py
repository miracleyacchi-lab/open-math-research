#!/usr/bin/env python3
"""Read original Lean literal row/Padé tapes. Numerical feasibility only."""
import hashlib,json,re,sys,time
from pathlib import Path
def literal(text,name):
    return int(re.search(rf"^def {name} : (?:Nat|ℕ) := (0x[0-9a-f]+|[0-9]+)$",
                         text,re.MULTILINE)[1],0)
def lanes(a,w,n):
    return [(a>>(w*j))&((1<<w)-1) for j in range(n)]
def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()
A,P=map(Path,sys.argv[1:])
a,p=A.read_text(),P.read_text()
n=literal(a,"n"); mod=1009
q=lanes(literal(p,"packedQ"),40,n+1)
s=lanes(literal(p,"packedmoments"),40,2*n)
u=lanes(literal(a,"obsTape"),10,n)
x=lanes(literal(a,"firstTape"),10,n)
rows=[]
for row in lanes(literal(a,"rowTape"),352,n):
    pairs=[(e%4096,e//4096) for e in lanes(row,22,16) if e]
    assert all(j<n and 0<w<mod for j,w in pairs)
    rows.append(pairs)
assert q[0]==1 and q[-1]!=0 and all(0<=a<mod for a in q+u+x)
start=time.monotonic()
weighted=[0]*n
for k in range(n+1):
    a=q[n-k]
    if k<n:
        assert sum(xi*ui for xi,ui in zip(x,u))%mod==s[k]
    if a: weighted=[wi+a*xi for wi,xi in zip(weighted,x)]
    if k<n: x=[sum(w*x[j] for j,w in row)%mod for row in rows]
assert all(a%mod==0 for a in weighted)
print(json.dumps(dict(status="numerical only",dimension=n,modulus=mod,
    sparse_entries=sum(map(len,rows)), nonzero_Q=sum(a!=0 for a in q),
    checked_moments=n,max_integer_sum=max(weighted),weighted_zero_mod=mod,
    row_tape_source_sha256=digest(A),pade_source_sha256=digest(P),
    recurrence="sum(k=0..n, Q[n-k]*A^k*v)=0",wall_s=round(time.monotonic()-start,6)),
    indent=2))
