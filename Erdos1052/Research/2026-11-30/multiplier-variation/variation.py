#!/usr/bin/env python3
"""Exact multiplier-change certificates for the ordinary prime forest.
All inputs are conditional except the explicit known controls. Standard library.
Usage: python variation.py conditional_inputs.json > result.json
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import isqrt,prod,gcd
import json,sys

A=(2,4,8,16)
def primes_to(n):
    s=bytearray(b'\1')*(n+1);s[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if s[p]:s[p*p::p]=b'\0'*((n-p*p)//p+1)
    return [p for p in range(2,n+1) if s[p]]
PRIMES=primes_to(1000000)
SMALL=tuple(p for p in PRIMES if p<=10000)
@lru_cache(None)
def trial(n):
    """0 for proved prime; divisor for composite; raises if trial range is insufficient."""
    if n<2:return 1
    for p in PRIMES:
        if p*p>n:return 0
        if n%p==0:return p
    raise ValueError('insufficient exact prime table: '+str(n))
@lru_cache(None)
def factor(n):
    ans={}
    for p in PRIMES:
        if p*p>n:break
        while n%p==0:ans[p]=ans.get(p,0)+1;n//=p
    if n>1:
        assert trial(n)==0
        ans[n]=ans.get(n,0)+1
    return ans

def forest(S):
    S=set(S); children={}; weight={}; parent={}
    for p in sorted(S):
        assert p not in (2,5) and trial(p)==0
        f=factor(p+1).copy();h,t=f.pop(2,0),f.pop(5,0)
        assert h>=1 and all(k==1 for k in f.values())
        for c in f:
            assert c in S and c<p and c not in parent
            parent[c]=p
        children[p]=tuple(f);weight[p]=(h,t)
    roots=sorted(S-set(parent)); u=sum(h for h,t in weight.values());v=sum(t for h,t in weight.values())
    assert Q(2**u*5**v,prod(roots))==prod((Q(p+1,p) for p in S),start=Q(1))
    unary={p for p in S if len(children[p])==1}
    leaves={p for p in S if not children[p]};branches=S-unary-leaves
    J={p for p in unary if children[p][0] in unary and weight[p]!=weight[children[p][0]]}
    starts={p for p in unary if children[p][0] not in unary}
    crit=leaves|branches|starts|J
    K={p for p in S-leaves if weight[p]!=(1,0)}
    assert len(J)<=2*len(K) and len(branches)<=len(leaves)-len(roots)
    assert len(crit)<=2*(len(leaves)+len(branches))+len(J)<=4*len(leaves)-2*len(roots)+len(J)
    # Optimal representatives can vary with the forest; even h is unrestricted.
    counts={r:Counter(weight[p][0] for p in unary if weight[p][1]==0 and weight[p][0]%4==r) for r in (1,3)}
    rep={r:(min(counts[r],key=lambda x:(-counts[r][x],x)) if counts[r] else r) for r in (1,3)}
    bad={p for p in unary if weight[p][1]>0 or (weight[p][0]%2==1 and weight[p][0]!=rep[weight[p][0]%4])}
    assert len(J)<=5*(len(leaves)+len(branches))+7*len(bad)
    # Independently check each maximal consecutive good block in the unary forest.
    good=unary-bad; seen=set(); runs=[]
    for b in sorted(good):
        if children[b][0] in good:continue
        seq=[];p=b
        while p in good:
            assert p not in seen;seen.add(p);seq.append(p);p=parent.get(p,0)
        changes=sum(weight[p]!=weight[q] for p,q in zip(seq,seq[1:]));assert changes<=5
        runs.append(changes)
    assert seen==good
    return dict(roots=roots,children=children,weight=weight,u=u,v=v,L=len(leaves),branch_count=len(branches),K=len(K),J=len(J),variation_critical=len(crit),bad=len(bad),representatives=rep,good_blocks=len(runs),max_good_changes=max(runs,default=0),critical_set=crit)

def order_mod(b,m):
    assert gcd(b,m)==1
    if m%b==1:return b
    d=b-1
    for p in factor(d):
        while d%p==0 and pow(m,d//p,b)==1:d//=p
    assert pow(m,d,b)==1
    return d

def ray(b,H,children,w):
    if len(children)!=1:return [b],dict(kind='nonunary_root')
    h,t=w;m=2**h*5**t;period=order_mod(b,m);seq=[b]
    for j in range(1,period+1):
        q=m*seq[-1]-1
        if q<=H:return seq,dict(kind='missing_prefix',q=q)
        if q==5:return seq,dict(kind='excluded_5',q=q)
        for r in SMALL:
            if r*r>q:break
            if q%r==0:return seq,dict(kind='divisor',q=q,d=r)
        for base in (2,3,5,7,11,13):
            if base<q and pow(base,q-1,q)!=1:return seq,dict(kind='fermat_failure',q=q,base=base)
        if j==period:
            assert 1<b<q and q%b==0
            return seq,dict(kind='divisor',q=q,d=b)
        # Surviving candidate is NOT certified prime. Relaxation is safe.
        seq.append(q)
    raise AssertionError('missing finite stop')

def least_gap(F,base,h):
    assert 0<F<2 and h>=1
    threshold=F/(2-F);z=base**h
    while z<=threshold:z*=base;h+=1
    return Q(2*z,z+1)-F,h

def resolve(S,H,emin):
    f=forest(S);roots=f['roots'];u,v=f['u'],f['v'];w=f['weight'];children=f['children']
    rows=[]
    for b in roots:
        seq,stop=ray(b,H,children[b],w[b]);rows.append(dict(vertices=seq,stop=stop))
    num=ret=0;delta=None; witness=None;maxf=Q(0)
    for js in product(*(range(len(r['vertices'])) for r in rows)):
        num+=1;U=u+sum(j*w[b][0] for j,b in zip(js,roots));V=v+sum(j*w[b][1] for j,b in zip(js,roots))
        R=prod(r['vertices'][j] for j,r in zip(js,rows));F=Q(2**U*5**V,R)
        if F>=2:continue
        ret+=1;maxf=max(maxf,F)
        for base,h0 in ((2,max(1,U)),(5,max(emin,V))):
            gap,h=least_gap(F,base,h0)
            if delta is None or gap<delta:delta=gap;witness=[list(js),base,h]
    assert ret>0 and delta>0
    m=max(1,H.bit_length())
    while Q(4*(m+1)**2+10,2**m)>=delta:m+=1
    assert 2**m>H
    return dict(H=H,roots=roots,rays=rows,choices=num,retained=ret,max_prefix_ratio=str(maxf),gap=str(delta),gap_witness=witness,m=m,cutoff=2**m,stats={k:f[k] for k in ('L','branch_count','K','J','variation_critical','bad','representatives','good_blocks','max_good_changes')})

@lru_cache(None)
def bounded_path(b):
    """Complete exact traversal of four small multipliers, prime by trial division."""
    length=0;end=b;edges=0
    for m in A:
        q=m*b-1
        if q==5 or trial(q)!=0:continue
        l,t,c=bounded_path(q);length=max(length,1+l);end=max(end,t);edges+=1+c
    return length,end,edges

def generic():
    out=[]
    for H in (100,1000,10000,100000):
        vals=[(p,*bounded_path(p)) for p in PRIMES if 3<=p<=H and p!=5]
        out.append(dict(H=H,starts=len(vals),max_edges=max(x[1] for x in vals),max_end=max(x[2] for x in vals),edge_occurrences=sum(x[3] for x in vals),edge_winner=max(vals,key=lambda x:x[1]),endpoint_winner=max(vals,key=lambda x:x[2])))
    return out

def residue_audit():
    # Exact two odd-label table, no primality inference from residues.
    table={str(r):{str(m):(m*r-1)%5 for m in (2,8) if (m*r-1)%5 in (1,2,3)} for r in (1,2,3)}
    assert table=={'1':{'2':1,'8':2},'2':{'2':3},'3':{'8':3}}
    cases=0; maxperiod=0
    mult=[m for m in range(2,201,2) if set(factor(m))<={2,5}]
    for b in PRIMES:
        if b>1000:break
        if b in (2,5):continue
        for m in mult:
            # Independent affine orbit, not order_mod's multiplicative-order calculation.
            s=0
            for j in range(1,b+1):
                s=(m*s-1)%b
                if s==0:break
            else:raise AssertionError('nonreturn')
            assert j==order_mod(b,m)
            cases+=1;maxperiod=max(maxperiod,j)
    return dict(table=table,period_cases=cases,maxperiod=maxperiod,multipliers=mult)

def main():
    inp=json.load(open(sys.argv[1]));S=set(inp['prefix']);rem=inp['remaining'];assert len(S)==68 and len(set(rem))==69
    P={3,7,11,13,19,37,79,109,157,313};a,e=18,4
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
    F=forest(P);C=F['critical_set'];controls=[]
    for H in (2,3,7,10,20,40,80,100,160,320,1000):
        T={p for p in P if p<=H};r=resolve(T,H,1);U=r['cutoff']
        if max(a,e)>=r['m']:assert any(H<p<=U for p in C)
        if not any(H<p<=U for p in C):assert {p for p in P if p<=U} <= T|{p for row in r['rays'] for p in row['vertices']}
        controls.append(r)
    base=resolve(S,227903678,41);branches=[dict(extra=p,**resolve(S|{p},p,41)) for p in rem]
    print(json.dumps(dict(status='MULTIPLIER_VARIATION_EXACT_AUDIT_ACCEPTED',residues=residue_audit(),generic=generic(),controls=controls,conditional_base=base,conditional_branches=branches,new_closed_branches=0),indent=2))
if __name__=='__main__':main()
