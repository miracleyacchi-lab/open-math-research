"""Exact arithmetic regression tests for selected-packet cap; no tests replace Matveev."""
from fractions import Fraction as F
from math import prod,isqrt
import json,random


def factors(x):
    d={}; p=2
    while p*p<=x:
        while x%p==0: d[p]=d.get(p,0)+1;x//=p
        p=3 if p==2 else p+2
    if x>1:d[x]=d.get(x,0)+1
    return d


def closure(Q):
    f=factors(Q);w=f.pop(5,0);root=list(f)
    if 2 in f or any(k!=1 for k in f.values()):return None
    seen={};todo=root[:]
    while todo:
        p=todo.pop()
        if p in seen:return None
        g=factors(p+1);h=g.pop(2,0);t=g.pop(5,0)
        if not h or any(v!=1 for v in g.values()):return None
        seen[p]=(h,t,tuple(g));todo.extend(g)
    H=sum(h for h,t,c in seen.values());W=w+sum(t for h,t,c in seen.values())
    ratio=prod((F(p+1,p) for p in seen),start=F(1))
    assert ratio*Q==2**H*5**W
    return seen,H,W,ratio


def check_source(n,M):
    Q=2**n+1 if M is None else (2**n+1)//(2**M+1)
    if M is not None: assert Q*(2**M+1)==2**n+1
    result=closure(Q)
    if result is None:return 'duplicate_or_square'
    seen,H,W,R=result;K=len(seen)
    if R>=2:return 'ratio_ge_2'
    assert K<=H<=n+1 and W<=n+1
    z=H-n+(M or 0);T=F(2)**z*5**W
    p=sorted(seen);s=0;prefix=F(1);stages=0
    V=T*(1+F(1,2**M)) if M is not None else T
    assert V/R==1+F(1,2**n)
    L=2**40*(1+(n+2).bit_length());d=(2*K+2).bit_length()+1;D=L+d+3
    assert D<=2**42*(1+(n+2).bit_length())
    for j in range(K+1):
        den=prefix.denominator
        assert (j==0 and den==1) or (den>1 and den%2 and den%5)
        nxt=p[j] if j<K else None
        if M is not None and W>0:
            assert T!=prefix
            upper=F(2,2**M)+(F(2*K,nxt) if nxt else 0)
            assert abs(T/prefix-1)<=upper
            m=min(M,nxt.bit_length()-1) if nxt else M
            assert m<L*(1+s)+d
        assert V/prefix>1
        upper=F(2,2**n)+(F(2*K,nxt) if nxt else 0)
        assert V/prefix-1<=upper
        m=nxt.bit_length()-1 if nxt else n
        assert m<L*((M or 0)+2+s)+d
        if nxt: s+=nxt.bit_length();prefix*=F(nxt+1,nxt)
        stages+=1
    if M is not None and W==0:
        assert R==F(2**M+1,2**M)*F(2**n,2**n+1)
        assert 2**M<16*(K+2)*2**K
        assert n//M<=2**(K+1)+1
    return {'vertices':K,'W':W,'stages':stages,'n':n,'M':M}


def runs(n):
    s=bin(n)[2:]
    return sum(c=='1' and (i==0 or s[i-1]=='0') for i,c in enumerate(s))


def make_forest(M,K,rng):
    """Synthetic integer trees with disjoint node identities (primality not assumed)."""
    data=[];roots=[];all_terms=[]
    for i in range(K):
        take=rng.randrange(min(3,len(roots))+1);children=rng.sample(roots,take)
        for c in children:roots.remove(c)
        h=M+1+rng.randrange(10) if not children else rng.randrange(1,11)
        value=(2**h)*prod(data[c]['p'] for c in children)-1
        terms=[(1,h)]
        for c in children:terms=[(a*b,e+f) for a,e in terms for b,f in data[c]['terms']]
        terms.append((-1,0))
        lead=h if not children else h+data[children[0]]['lead'] if len(children)==1 and data[children[0]]['lead'] is not None else None
        data.append(dict(p=value,terms=terms,lead=lead));roots.append(i)
    for node in data:
        assert node['p']==sum(s*2**e for s,e in node['terms'])
    terms=[(1,0)]
    for r in roots:terms=[(a*b,e+f) for a,e in terms for b,f in data[r]['terms']]
    Q=prod(data[r]['p'] for r in roots)
    assert sum(s*2**e for s,e in terms)==Q and len(terms)<=2**K
    assert runs(Q)<=len(terms)
    y=F(1,2**M);A=F(0);S=F(0);ratio=F(1)
    for v in data:
        p=v['p'];S+=F(1,p);ratio*=F(p+1,p)
        if v['lead'] is None:assert F(1,p)<y*y
        else:
            a=F(1,2**(v['lead']-M));A+=a
            assert y*a<F(1,p)<=y*a/(1-y)
    assert S<=y*A/(1-y)+K*y*y
    if A>=1:assert ratio>1+y
    else:
        assert A<=1-F(1,2**K)
        if y<=F(1,16*(K+2)*2**K):
            assert ratio<1+y-y*F(1,2**(K+1))
            assert 1+y-y*F(1,2**(K+1))<(1+y)/(1+y**3)
            return 'large_M_gap'
    return 'other'


def main():
    rng=random.Random(1052);counts={'large_M_gap':0,'other':0};sources=[]
    for b in (1,2,4,8,16,32):
        sources.append(check_source(b,None))
        for q in (3,5,7,11,13,17,19,23,29,31):
            M=b
            while M*q<=36:
                sources.append(check_source(M*q,M));M*=q
    for _ in range(600):
        K=rng.randrange(1,11);M=rng.randrange(1,45)
        counts[make_forest(M,K,rng)]+=1
    # Nonzero upper bound constant: 3^(9/2)<141; ln 2>1/2.
    assert F(14,10)*30**6*141*4 < 2**40
    # Exact q-block structure (for M=1, the low blocks merge).
    blocks=0
    for M in range(1,17):
        x=2**M
        for q in range(3,64,2):
            Q=(x**q+1)//(x+1)
            assert Q==1+(x-1)*sum(x**(2*i-1) for i in range(1,(q+1)//2))
            assert runs(Q)==(q-1)//2+(M>1)
            blocks+=1
    # Illustrative finite exponent bounds: only the bit length of the exponent is displayed.
    for K in range(1,101):
        m=K+1;E=1024*m*m
        assert 2+84*m+4*m*32*m<E
        assert 2*K+4<E
    print(json.dumps({'status':'EXACT_PACKET_VERTEX_ARITHMETIC_ACCEPTED','synthetic_forests':counts,'actual_source_rows':sources,'source_count':len(sources),'q_binary_block_checks':blocks,'cap_constant_checks':100},indent=2,sort_keys=True))

if __name__=='__main__':main()
