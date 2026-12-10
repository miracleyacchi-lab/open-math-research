from array import array
from math import isqrt
from collections import defaultdict
import json,time
P=2_000_000
E=5000
spf=array('I',range(P+2))
for p in range(2,isqrt(P+1)+1):
    if spf[p]==p:
        for z in range(p*p,P+2,p):
            if spf[z]==z:spf[z]=p
primes=[p for p in range(3,P+1,2) if spf[p]==p and p!=5]
def fac(n):
    f={}
    while n>1:
        p=spf[n]; n//=p; f[p]=f.get(p,0)+1
    return f
def order(p):
    t=p-1
    for q in fac(t):
        while t%q==0 and pow(5,t//q,p)==1:t//=q
    return t
roots=defaultdict(list)
for p in primes:
    o=order(p)
    if o%2==0 and o//2<=E:roots[o//2].append(p)
print('primes',len(primes),'root_orders',len(roots),'root_count',sum(map(len,roots.values())),flush=True)
# Exact recursive closure records, stopping on the first ordinary valuation conflict.
def witness(d):
    rt=[]
    for k in range(1,d+1,2):
        if d%k==0:rt.extend(roots.get(d//k,()))
    for p in sorted(rt):
        if p%3==2:return {'d':d,'q':p,'edges':[(0,p,1)],'kind':'support'}
    seen={};todo=[];edges=[];seen_rows=set()
    def add(parent,q,e):
        if q in (2,5):return None
        edges.append((parent,q,e))
        if e>1 or q in seen:
            return {'d':d,'q':q,'edges':edges,'conflict':[seen.get(q),parent],'root_count':len(rt)}
        seen[q]=parent;todo.append(q)
    for p in sorted(rt):
        v=2 if pow(5,d,p*p)==p*p-1 else 1
        w=add(0,p,v)
        if w:return w
    while todo:
        p=todo.pop()
        if p in seen_rows:continue
        seen_rows.add(p)
        for q,e in sorted(fac(p+1).items()):
            w=add(p,q,e)
            if w:return w
    return None
# Only retain minimal classes under odd divisibility.
found={};covers={};
for d in range(1,E+1):
    if d in covers:continue
    w=witness(d)
    if w:
        found[d]=w
        for e in range(d,E+1,2*d):covers[e]=d
D=[5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38]
def literal(e):return e>=41 and (e%2==0 or e%6==1) and e%8!=0 and all(e%(2*d)!=d for d in D) and all(e%p for p in [11497,18013,11071])
L=[e for e in range(41,E+1) if literal(e)]
new=[d for d in found if literal(d)]
print('classes',len(found),'literal classes',len(new),'literal range',len(L),'excluded',sum(e in covers for e in L),'survive',sum(e not in covers for e in L))
print('support_count',sum(w.get('kind')=='support' for w in found.values()))
print('first survivors',[e for e in L if e not in covers][:20])
old=[43,44,46,52,58,61,67,68,73,74,79]
combined=[e for e in L if e in covers or any(e%(2*d)==d for d in old)]
sib=[e for e in range(41,E+1) if e%8==0 and all(e%(2*d)!=d for d in D) and (e&-e).bit_length()-1 not in [19,23,24,32]]
print('prior_11_union',len(combined),'extra',len(combined)-sum(e in covers for e in L),'sibling_range',len(sib),'sibling_excluded',sum(e in covers for e in sib))
# trim each witness to only conflicting edges and ancestors (0=source)
def trim(w):
    if w.get('kind')=='support':return {'d':w['d'],'q':w['q'],'kind':'support','edges':w['edges']}
    rows={}
    for e in w['edges']:
        p,q,k=e
        rows.setdefault(q,[]).append((p,q,k))
    need=set(); stack=[tuple(e) for e in rows[w['q']]]
    while stack:
        e=stack.pop()
        if e in need:continue
        need.add(e)
        if e[0]:stack.extend(rows[e[0]])
    es=sorted(need,key=lambda z:(0 if z[0]==0 else 1,-z[0],z[1]))
    return {'d':w['d'],'q':w['q'],'kind':'collision','edges':[list(e) for e in es]}
with open('witnesses.json','w') as f:json.dump([trim(w) for w in found.values()],f,separators=(',',':'));f.write('\n')
with open('sieve_summary.json','w') as f:json.dump({'prime_bound':P,'exponent_bound':E,'classes':len(found),'literal_class_count':len(new),'literal_count':len(L),'literal_excluded':sum(e in covers for e in L),'literal_survive':sum(e not in covers for e in L)},f,indent=2)
