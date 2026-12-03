"""Exact controls for the dominant-frontier theorem (not a proof of Evertse)."""
from fractions import Fraction as F
from itertools import combinations
from math import prod, gcd, lcm, isqrt
from functools import lru_cache
from random import Random
import json

@lru_cache(None)
def prime(n):
    return n>=2 and (n==2 or n%2 and all(n%d for d in range(3,isqrt(n)+1,2)))

def strip(n,b):
    while (g:=gcd(n,b))>1: n//=g
    return n

def ratio(labels):return prod((F(p+1,p) for p in labels),start=F(1))

def check(nodes):
    roots=set();N=1
    for p,(m,ch) in sorted(nodes.items()):
        assert m>=2 and m%2==0 and strip(m,10)==1
        assert len(ch)==len(set(ch)) and set(ch)<=roots and p+1==m*prod(ch)
        roots.difference_update(ch);roots.add(p);N*=m
    assert ratio(nodes)==F(N,prod(roots))
    return N,roots

def gen():
    rng=Random(20261203); out=[]
    leaves=[3,7,19,31,79,127,199,499]
    sm=sorted({2**h*5**t for h in range(1,15) for t in range(5)})
    for actual,count in [(True,240),(False,480)]:
        for i in range(count):
            if actual:p=rng.choice([31,79,127,199,499,1279])
            else:p=2**rng.randrange(6,13)*5**rng.randrange(0,3)-1
            nodes={p:(p+1,[])}
            lows=[x for x in leaves if x<p]
            for x in rng.sample(lows,rng.randrange(1,min(4,len(lows))+1)):nodes[x]=(x+1,[])
            roots=set(nodes);last=p
            for _ in range(i%6):
                opts=[]
                for k in range(min(3,len(roots))+1):
                    for ch in combinations(sorted(roots),k):
                        d=prod(ch)
                        for m in sm:
                            x=m*d-1
                            if x>p*p:break
                            if x>last and x!=5 and (not actual or prime(x)):opts.append((x,m,list(ch)))
                if not opts:break
                # Bias half the controls to consume a root from the old small frontier.
                attach=[o for o in opts if any(c<p for c in o[2])]
                x,m,ch=rng.choice(attach if attach and i%2==0 else opts)
                nodes[x]=(m,ch);roots.difference_update(ch);roots.add(x);last=x
            if actual:
                x=2**31-1;assert x>p*p and prime(x);nodes[x]=(x+1,[])
            else:
                m=2;d=prod(roots)
                while m*d-1<=p*p:m*=2
                x=m*d-1;nodes[x]=(m,sorted(roots))
            out.append({'kind':'prime' if actual else 'relaxed','p':p,'nodes':[[x,m,ch] for x,(m,ch) in sorted(nodes.items())]})
    return out

def verify_cut(row):
    nodes={x:(m,ch) for x,m,ch in row['nodes']};p=row['p'];N,roots=check({x:v for x,v in nodes.items() if x<=p});check(nodes)
    assert p in roots;Q=prod(roots-{p});assert Q>1
    T=ratio(nodes);A,B=T.numerator,T.denominator;V=B*N;r=A*p*Q-V;assert r>0
    window=[x for x in sorted(nodes) if p<x<=p*p];k=len(window);K=max(1,k)
    endpoints={p:(True,1,F(0))};terms=[];den=[];attached=0
    for x in window:
        m,ch=nodes[x];high=[c for c in ch if c>=p];low=[c for c in ch if c<p];assert len(high)<=1
        attached+=len(low);mm=m*prod(low)
        if high:
            old,d,s=endpoints.pop(high[0]);d*=mm;s+=F(1,d)
        else:
            old=False;d=mm;s=F(1,d)
        endpoints[x]=(old,d,s);terms.append(F(A*Q if old else V,d));den.append(d)
    s0=next(s for old,d,s in endpoints.values() if old);us=[s for old,d,s in endpoints.values() if not old]
    J=prod((1-u for u in us),start=F(1));U=sum(us,F(0));assert 0<=s0<1 and all(0<u<F(2,p) for u in us)
    H=ratio(x for x in nodes if x<=p*p);assert H==F(N,1)/(Q*(p-s0)*J)
    Z=A*Q*(p-s0)*J-V;L=F(r)-sum(terms,F(0));assert Z>0 and L>0
    assert L==Z/J+V*(1/J-1-U)
    assert all(d<=2*p*p and Q%strip(d,10)==0 for d in den)
    D=lcm(*den) if den else 1;assert D<=4*p**4*Q and Q%strip(D,10)==0
    vec=[D*r]+[-int(D*v) for v in terms];assert all((D*v).denominator==1 for v in terms)
    assert sum(vec)==D*L and all(v<0 for v in vec[1:]);assert max(map(abs,vec))==D*r<=4*A*p**5*Q**2
    Sbase=10*A*B
    free=[strip(abs(z),Sbase) for z in vec]
    assert prod(free)<=Q**(2*K+1)*strip(r,Sbase)
    tail=sum((F(1,x) for x in nodes if x>p*p),F(0));assert Z<=A*p*Q*tail
    if p>=4*K:assert J>=F(1,2) and L<=2*Z+F(8*A*K*K*Q,p)
    return {'vertices':k,'attachments':attached,'new_paths':len(us),'nonsmooth_den':int(strip(D,10)>1),'prefactor_nontrivial':int(prod(free)>1),'upper_test':int(p>=4*K),'dominant_K1':int(Q**8<=p)}

def main():
    rows=gen();open('controls.json','w').write(json.dumps(rows,sort_keys=True)+'\n')
    sums={};pc=0
    for row in rows:
        if row['kind']=='prime':assert all(prime(x) for x,_,_ in row['nodes']);pc+=1
        d=verify_cut(row)
        for k,v in d.items():sums[k]=sums.get(k,0)+v
    print(json.dumps({'status':'EXACT_DOMINANT_FRONTIER_CONTROLS_ACCEPTED','models':len(rows),'prime_models':pc,'relaxed_models':len(rows)-pc,**sums},sort_keys=True,indent=2))
if __name__=='__main__':main()
