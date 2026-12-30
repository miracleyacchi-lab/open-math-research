"""Verified integer input and forced component search, valid for 1 <= v2(n) <= 200.
No external packages. Run from an unmodified checkout, without -O."""
from pathlib import Path
from math import prod,isqrt,gcd,lcm
from fractions import Fraction as F
from functools import lru_cache
import json, hashlib
from odd_side import search_odd

if not __debug__:raise RuntimeError("assertions required")
folder=Path(__file__).parent
assert hashlib.sha256((folder/'odd_side.py').read_bytes()).hexdigest()=="bb18a7523baebdc370f146ed96320e6703a8e3b8231077baf443f02381f590b9"
def data(kind):
    out={}
    for f in sorted(folder.glob(kind+"*.jsonl")):
        for line in f.read_text().splitlines():
            n,entry=json.loads(line)
            assert isinstance(n,int) and n>0 and n not in out
            out[n]=entry
    return out
proof=data('primes')
def pairs(f):
    terms=tuple((int(q),j) for q,j in f.items())
    assert all(isinstance(j,int) and j>=1 and q>=2 for q,j in terms)
    assert len(set(q for q,j in terms))==len(terms)
    return terms
@lru_cache(None)
def prime(p):
    assert p>=2
    if p<=4000:
        assert all(p%d!=0 for d in range(2,isqrt(p)+1))
        return True
    witness,F0=proof[p]
    terms=pairs(F0)
    assert prod(q**j for q,j in terms)==p-1
    assert pow(witness,p-1,p)==1
    for q,j in terms:
        assert q<p and prime(q)
        assert gcd(pow(witness,(p-1)//q,p)-1,p)==1
    return True
for p in proof: assert prime(p)
rows={}
for n,raw in data('rows').items():
    terms=pairs(raw)
    assert prod(q**e for q,e in terms)==n
    assert all(prime(q) for q,e in terms)
    rows[n]=terms
print("certificates",len(proof),"row decompositions",len(rows))
def local(t):
    if t in rows:return rows[t]
    assert t<=2**40
    L=[]
    u=2
    while u*u<=t:
        if t%u==0:
            j=0
            while t%u==0:t//=u;j+=1
            L.append((u,j))
        u=3 if u==2 else u+2
    if t>1:L.append((t,1))
    return L

def forest(seed,p,partial=False):
    # p=0 denotes no stop. Stop at the first repeated odd prime.
    stack=list(seed)
    seen={}
    x=h=0
    while stack:
        r,d=stack.pop()
        if r==2:
            h+=d
        elif r==p:
            x+=d
        elif r in seen:
            return False,seen,x,h
        else:
            seen[r]=d
            q=r**d
            if partial and q+1 not in rows:
                return True,seen,x,h  # never use missing data as a contradiction
            stack.extend(local(q+1))
    return True,seen,x,h
def value(vals):
    return prod(r**j for r,j in vals.items())
def exact(vals):
    assert all(e>=1 and prime(p) for p,e in vals.items())
    n=value(vals)
    assert prod(p**e+1 for p,e in vals.items())==2*n
    return n

# For the first conflict in a no-stop traversal, at least one encountered
# prime must be exceptional.  If no conflict occurs, a positive transfer
# to an exceptional p must meet it during this same traversal.
wins={}
odd={}
tests=survivors=nodes=0
for a in range(1,201):
    Y=2**a+1
    ok,C,_,H=forest(rows[Y],0)
    if ok:
        assert H==a+1
        n=exact({2:a,**C})
        wins[n]=sum(C.values())+a-2*(len(C)+1)+3
    for p in sorted(C):
        tests+=1
        ok,B,x,h=forest(rows[Y],p)
        if not ok or x==0 or a+1-h!=(p**x).bit_length():continue
        assert (Y*prod(q**d+1 for q,d in B.items())==(1<<h)*value(B)*p**x)
        survivors+=1
        if (p,x) not in odd:
            count,states=search_odd(p,x)
            odd[p,x]=states
            nodes+=count
        S=odd[p,x]
        print("candidate",a,p,x,"odd-side rows",len(S))
        for v,w,e,A in S:
            assert (v,w)==(p,x) and e>=2
            # The forced p-side is deterministic. Any true terminal
            # record must agree with it, including all prime powers.
            start=p**e+1
            assert start in rows or start<=2**40
            st=list(local(start))
            values={}
            returned=0
            while st:
                r,j=st.pop()
                if r==2:continue
                if r==p:returned+=j;continue
                if r in values:break
                values[r]=j
                st.extend(local(r**j+1))
            else:
                if e!=x+returned or tuple(sorted(r**j for r,j in values.items()))!=tuple(A): continue
                common=sorted(set(values)&set(B))
                if common:
                    print("collision",a,p,x,e,common)
                    continue
                n=exact({2:a,p:e,**B,**values})
                wins[n]=a+e+sum(B.values())+sum(values.values())-2*(2+len(B)+len(values))+3
print("binary exponents",200,"tested",tests,"surviving",survivors,"pairs",len(odd),"odd nodes",nodes)
assert wins=={6:1,60:1,90:1,87360:3,146361946186458562560000:11}
print("exact solutions",sorted(wins.items()))

# Infinite classes via fixed odd divisors of 2^a+1.
def conflict(seed):
    ok,C,_,_=forest(seed,0,True)
    return (not ok) and all(not forest(seed,p,True)[0] for p in C)
def v2(u):return (u&-u).bit_length()-1
classes=[]
for d in range(1,201):
    seed=tuple((p,j) for p,j in rows[2**d+1] if p!=2)
    if not conflict(seed):continue
    for pair in sorted(seed,reverse=True):
        kept=tuple(r for r in seed if r!=pair)
        if conflict(kept):seed=kept
    assert conflict(seed)
    # Select only classes giving a positive improvement of the
    # two-term inclusion-exclusion lower bound.
    density=F(1,2*d)*prod(F(p-1,p) for p,j in seed)
    deduction=sum(F(1,2*lcm(d,e)) for e,_,_,_ in classes if v2(d)==v2(e))
    if density>deduction:classes.append((d,seed,density,deduction))
for d,seed,_,_ in classes:
    print("exclude",d,"odd multiples with multiplier coprime to",seed)
lower=sum((a-b for _,_,a,b in classes),F(0))
print("classes",len(classes),"lower bound in millionths",int(lower*10**6))
assert lower>F(1,10)
