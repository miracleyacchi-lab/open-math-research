"""Independent exact checks: rebuild paths from parent links and search by
prime-label scan (not subset/smooth generation)."""
import json
from fractions import Fraction as F
from math import prod,gcd,isqrt,lcm
from functools import lru_cache
from collections import deque

@lru_cache(None)
def factors(n):
    out=[];d=2
    while d*d<=n:
        while n%d==0:n//=d;out.append(d)
        d+=1 if d==2 else 2
    if n>1:out.append(n)
    return tuple(out)

def ratio(ps):
    R=F(1)
    for p in ps:R*=F(p+1,p)
    return R

def outside(n,base):
    # Strip all primes dividing base, without factoring its large value.
    g=gcd(n,base)
    while g>1:n//=g;g=gcd(n,base)
    return n

def model(row):
    p=row['p'];nodes={x:(m,tuple(ch)) for x,m,ch in row['nodes']};ps=sorted(nodes)
    parent={}
    for x,(m,ch) in nodes.items():
        assert x+1==m*prod(ch) and m%2==0 and set(factors(m))<={2,5}
        if row['kind']=='prime':
            assert factors(x)==(x,)
            assert tuple(sorted(c for c in factors(x+1) if c not in (2,5)))==tuple(sorted(ch))
        for c in ch:assert c in nodes and c<x and c not in parent;parent[c]=x
    low=[x for x in ps if x<=p];old=[x for x in low if parent.get(x,p+1)>p]
    Q=prod(x for x in old if x!=p);assert p in old and Q>1
    f=ratio(low);N=f*p*Q;assert N.denominator==1;N=int(N)
    T=ratio(ps);A,B=T.numerator,T.denominator;V=B*N;r=A*p*Q-V
    window=[x for x in ps if p<x<=p*p];K=max(1,len(window));W=set(window)
    bases=[p]+[x for x in window if not any(c>=p for c in nodes[x][1])]
    terms=[];den=[];us=[];coverage=set();s0=F(0)
    for base in bases:
        xs=[];x=base
        if base!=p:xs.append(x)
        while parent.get(x) in W:x=parent[x];xs.append(x)
        assert not coverage.intersection(xs);coverage.update(xs)
        rr=F(1)
        for x in xs:
            rr*=F(x+1,x)
            d=(rr*x/p) if base==p else (rr*x)
            assert d.denominator==1;d=int(d);den.append(d);terms.append(F(A*Q if base==p else V,d))
        if base==p:
            s0=p*(1-1/rr);assert 0<=s0<1
        else:
            u=1-1/rr;us.append(u);assert 0<u<F(2,p)
    assert coverage==W and len(terms)==len(window)
    J=prod((1-u for u in us),start=F(1));U=sum(us,F(0));Fh=ratio(x for x in ps if x<=p*p)
    assert Fh==F(N,1)/(Q*(p-s0)*J)
    Z=A*Q*(p-s0)*J-V;L=r-sum(terms,F(0))
    assert L==Z/J+V*(1/J-1-U) and L>0 and Z>0
    # Individually recover each S-unit coefficient and its integer-vector
    # outside-S contribution. The positivity certifies every subsum nonzero.
    assert all(d<=2*p*p and Q%outside(d,10)==0 for d in den)
    D=lcm(*den) if den else 1;assert Q%outside(D,10)==0 and D<=4*p**4*Q
    X=[D*r]+[-D*t for t in terms];assert all(F(x).denominator==1 for x in X)
    assert sum(X)==D*L and max(abs(x) for x in X)==D*r and D*r<=4*A*p**5*Q**2
    assert prod(outside(abs(int(x)),10*A*B) for x in X)<=Q**(2*K+1)*outside(r,10*A*B)
    tail=sum((F(1,x) for x in ps if x>p*p),F(0));assert Z<=A*p*Q*tail
    if p>=4*K:assert L<=2*Z+F(8*A*K*K*Q,p)
    return len(window),sum(sum(c<p for c in nodes[x][1]) for x in window)

# An independent sieve supplies all candidate primes for the small closed rows.
# No primality assumption or smooth-child enumeration is shared with the search.
limit=100000
sieve=bytearray(b'\1')*(limit+1);sieve[0:2]=b'\0\0'
for j in range(2,isqrt(limit)+1):
    if sieve[j]:sieve[j*j:limit+1:j]=b'\0'*(((limit-j*j)//j)+1)
primes=[p for p in range(3,limit+1) if sieve[p] and p!=5]

def independent_search(row):
    B,C,K,T=row['B'],row['C'],row['K'],F(row['T']);D=4*(K+1)
    low=[p for p in primes if p<=B];queue=deque();initial=0
    for mask in range(1<<len(low)):
        R=1;F0=F(1);valid=True
        for j,p in enumerate(low):
            if not(mask>>j&1):continue
            cs=[v for v in factors(p+1) if v not in (2,5)];d=prod(cs)
            if len(cs)!=len(set(cs)) or R%d:valid=False;break
            R=R//d*p;F0*=F(p+1,p)
        if valid and F0<T:queue.append((B,R,F0,0));initial+=1
    n=e=mg=0;gap=T;largest=B
    while queue:
        lo,R,F0,bad=queue.popleft();n+=1;largest=max(largest,lo);gap=min(gap,T-F0)
        hi=max(B,C*C+1,int(1+6*K*T/(T-F0)));assert hi<=limit
        for p in primes:
            if p<=lo:continue
            if p>hi:break
            cs=[v for v in factors(p+1) if v not in (2,5)];d=prod(cs)
            if len(cs)!=len(set(cs)) or R%d:continue
            f=F0*F(p+1,p)
            if f>=T:continue
            Q=R//d;good=Q**D<=C**D*p;nb=0 if good else bad+1
            if nb>=K:continue
            mg+=int(good and any(v>B for v in factors(Q)))
            queue.append((p,Q*p,f,nb));e+=1
    assert (n,e,initial,largest,mg,F(row['delta']))==(row['nodes'],row['edges'],row['initial'],row['max_label'],row['multi_good'],gap/2)
    return n,e,mg

def main():
    models=json.load(open('controls.json'));stats=[model(row) for row in models]
    rows=json.load(open('gaps.json'));closed=[r for r in rows if r['status']=='CLOSED'];res=[independent_search(r) for r in closed]
    # Genuine example of two high roots with C=1,K=1,B=3. The root count
    # condition of the preceding report fails, while dominance succeeds.
    p=2**31-1;assert factors(p)==(p,) and 7**8<=p
    assert ratio([7,p])<2
    print(json.dumps({'status':'ALL_DOMINANT_FRONTIER_CERTIFICATES_REPRODUCED','models':len(models),'window_vertices':sum(x[0] for x in stats),'attachments':sum(x[1] for x in stats),'closed_gap_rows':len(closed),'open_gap_rows':len(rows)-len(closed),'search_nodes':sum(x[0] for x in res),'search_edges':sum(x[1] for x in res),'multiple_high_good_states':sum(x[2] for x in res),'genuine_two_high_example':[7,p]},sort_keys=True,indent=2))
if __name__=='__main__':main()
