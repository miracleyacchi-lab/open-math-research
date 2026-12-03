#!/usr/bin/env python3
"""Independent exact verification; deliberately does not import variation.py."""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt,prod
from itertools import product
import json,sys
@lru_cache(None)
def prime(n):
    return n>=2 and (n==2 or n%2!=0 and all(n%d for d in range(3,isqrt(n)+1,2)))
def decompose(n):
    a=b=0
    while n%2==0:n//=2;a+=1
    while n%5==0:n//=5;b+=1
    cs=[];d=3
    while d*d<=n:
        while n%d==0:cs.append(d);n//=d
        d+=2
    if n>1:cs.append(n)
    return a,b,cs
@lru_cache(None)
def small_path(p):
    n=0;qmax=p;edges=0
    for h in range(1,5):
        q=(p<<h)-1
        if q==5 or not prime(q):continue
        k,x,c=small_path(q);n=max(n,k+1);qmax=max(qmax,x);edges+=c+1
    return n,qmax,edges

def verify_prefix(S,row,emin):
    S=set(S);H=row['H'];data={p:decompose(p+1) for p in S}
    assert all(prime(p) and p not in (2,5) and p<=H for p in S)
    ch=[c for p in S for c in data[p][2]];assert len(ch)==len(set(ch)) and set(ch)<=S
    roots=sorted(S-set(ch));assert row['roots']==roots
    L=sum(not data[p][2] for p in S);B=sum(len(data[p][2])>1 for p in S)
    K=sum(bool(data[p][2]) and data[p][:2]!=(1,0) for p in S)
    J=sum(len(data[p][2])==1 and len(data[data[p][2][0]][2])==1 and data[p][:2]!=data[data[p][2][0]][:2] for p in S)
    C=L+B+J+sum(len(data[p][2])==1 and len(data[data[p][2][0]][2])!=1 for p in S)
    stat=row['stats'];assert (L,B,K,J,C)==tuple(stat[k] for k in ('L','branch_count','K','J','variation_critical'))
    h1=stat['representatives']['1'];h3=stat['representatives']['3'];assert h1%4==1 and h3%4==3
    bad=sum(len(data[p][2])==1 and (data[p][1]>0 or data[p][0]%2==1 and data[p][0] not in (h1,h3)) for p in S)
    assert bad==stat['bad'] and J<=10*L+7*bad and J<=2*K and C+2*len(roots)<=4*L+J
    assert len(row['rays'])==len(roots)
    for b,r in zip(roots,row['rays']):
        seq=r['vertices'];stop=r['stop'];assert seq[0]==b
        h,t,cs=data[b];m=(2**h)*(5**t)
        if stop['kind']=='nonunary_root':assert len(cs)!=1 and seq==[b];continue
        assert len(cs)==1 and all(y==m*x-1 and y>H and y!=5 for x,y in zip(seq,seq[1:]))
        q=m*seq[-1]-1;assert stop['q']==q
        if stop['kind']=='missing_prefix':assert q<=H
        elif stop['kind']=='excluded_5':assert q==5
        elif stop['kind']=='divisor':assert 1<stop['d']<q and q%stop['d']==0
        elif stop['kind']=='fermat_failure':assert 1<stop['base']<q and pow(stop['base'],q-1,q)!=1
        else:raise AssertionError(stop)
    F0=prod((Q(p+1,p) for p in S),start=Q(1));U=sum(x[0] for x in data.values());V=sum(x[1] for x in data.values());total=ret=0;mins=[];maxF=Q(0)
    for js in product(*(range(len(r['vertices'])) for r in row['rays'])):
        total+=1;F=F0;u=U;v=V
        for b,r,j in zip(roots,row['rays'],js):
            for q in r['vertices'][1:j+1]:F*=Q(q+1,q)
            u+=j*data[b][0];v+=j*data[b][1]
        if F>=2:continue
        ret+=1;maxF=max(maxF,F)
        for base,lo in ((2,max(u,1)),(5,max(v,emin))):
            z=base**lo
            while Q(2*z,z+1)<=F:z*=base
            mins.append(Q(2*z,z+1)-F)
    assert (total,ret,maxF,min(mins))==(row['choices'],row['retained'],Q(row['max_prefix_ratio']),Q(row['gap']))
    assert row['cutoff']==2**row['m']>H and Q(4*(row['m']+1)**2+10,row['cutoff'])<min(mins)

r=json.load(open(sys.argv[1]));inp=json.load(open(sys.argv[2]));assert r['status']=='MULTIPLIER_VARIATION_EXACT_AUDIT_ACCEPTED'
for row in r['generic']:
    vals=[small_path(p) for p in range(3,row['H']+1,2) if p!=5 and prime(p)]
    assert (len(vals),max(x[0] for x in vals),max(x[1] for x in vals),sum(x[2] for x in vals))==(row['starts'],row['max_edges'],row['max_end'],row['edge_occurrences'])
S=set(inp['prefix']);verify_prefix(S,r['conditional_base'],41)
assert [x['extra'] for x in r['conditional_branches']]==inp['remaining']
for x in r['conditional_branches']:verify_prefix(S|{x['extra']},x,41)
P={3,7,11,13,19,37,79,109,157,313}
assert (2**18+1)*(5**4+1)*prod(p+1 for p in P)==2**19*5**4*prod(P)
for x in r['controls']:verify_prefix({p for p in P if p<=x['H']},x,1)
print('INDEPENDENT_VARIATION_CERTIFICATES_ACCEPTED',r['generic'][-1]['starts'],len(r['conditional_branches']),len(r['controls']))
