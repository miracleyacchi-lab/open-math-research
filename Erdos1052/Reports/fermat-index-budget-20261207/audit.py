"""Exact integer regressions; no claim to test all H2 solutions."""
from math import isqrt, prod
import json

def factor(n):
    out={}; p=2
    while p*p<=n:
        while n%p==0:
            out[p]=out.get(p,0)+1; n//=p
        p=3 if p==2 else p+2
    if n>1: out[n]=out.get(n,0)+1
    return out

def divisors(n):
    ds=[1]
    for p,k in factor(n).items():
        ds=[x*p**j for x in ds for j in range(k+1)]
    return sorted(ds)

def mu(n):
    f=factor(n)
    return 0 if max(f.values(),default=0)>1 else (-1)**len(f)

def order(q):
    o=q-1
    for p in factor(o):
        while o%p==0 and pow(2,o//p,q)==1:o//=p
    assert pow(2,o,q)==1
    return o

def packet(d):
    n=z=1
    for v in divisors(d):
        m=mu(d//v)
        if m==1:n*=2**v+1
        if m==-1:z*=2**v+1
    assert n%z==0
    return n//z

out={}
rows=[]
for t in range(3,32,2):
    b=2**t-1; f=factor(b); ds=divisors(t)
    qs={j:min(q for q in f if order(q)==j) for j in ds if j>1}
    assert len(set(qs.values()))==len(ds)-1<=len(f)
    assert all(q>=2*j+1 for j,q in qs.items())
    assert (2*prod(qs.values())+1)**2>4**len(ds)*t**len(ds)
    L=len(f)
    assert len(ds)-1>=sum(factor(t).values())
    assert t<=max(factor(t))**L
    rows.append([t,b,len(ds),len(f),qs])
out['mersenne_rows']=rows
count=0
for d in range(3,1000,2):
    if mu(d):
        assert packet(d)%8==3
        count+=1
out['squarefree_packet_residues']=count
count=0; prime_checks=0
for b in range(1,32,2):
    fs=factor(2**b+1)
    assert prod(packet(d) for d in divisors(b))==2**b+1
    if any(k!=1 for k in fs.values()):continue
    for d in divisors(b):
        for p in factor(packet(d)):
            assert order(p)==2*d
            assert p%8 in (1,3)
            prime_checks+=1
        if d>1 and mu(d):
            assert any(p%8==3 for p in factor(packet(d)))
            count+=1
out['actual_squarefree_packet_checks']=count
out['actual_order_residue_checks']=prime_checks
# Fermat successors t=3 (prime) and t=4 (prime) are invalid local trees.
assert factor(257)=={257:1} and factor(65537)=={65537:1}
assert (257+1)%3==0 and (43+1)%11==0 and (11+1)%3==0 and (257+1)%43==0
assert (65537+1)%9==0
out['small_fermat_negative_controls']=[3,4]
# Pure arithmetic cap for arbitrary exponents and finite alphabet.
count=0
for t in range(3,10000,2):
    f=factor(t); tau=prod(k+1 for k in f.values()); L=tau-1
    assert sum(f.values())<=L and 2**len(f)<=tau
    assert t<=max(f)**L
    count+=1
out['index_cap_controls']=count
# LTE consequences on Mersenne indices, exact small factor data.
checks=0
for t in range(3,32,2):
    f=factor(2**t-1); tf=factor(t)
    assert sum(k-1 for k in f.values())>=sum(tf[q] for q in f if q in tf)
    checks+=1
out['mersenne_lte_controls']=checks
# Combined integer budget endpoint tests; synthetic X, not E solutions.
checks=0
for t in range(3,32,2):
    f=factor(2**t-1); r=len(f); s=sum(f.values())-r; B=max(factor(t))
    for u in range(1,128,2):
        fu=factor(u); om=sum(fu.values()); C=max(fu,default=2)
        X=2**r-1+s+(om+1)//2
        L=(X+1).bit_length()-1
        # Avoid forming a potentially enormous upper bound 2**(B**L).
        assert t<=B**L and u<=C**(2*(X-1))
        checks+=1
out['joint_cap_controls']=checks
assert order(19)==18
assert all(pow(2,2**t-1,19)!=18 for t in range(3,64,2))
out['prime19_controls']=31
out['status']='PASS: arithmetic regression only; no actual H2 witness or kernel verification'
print(json.dumps(out,sort_keys=True,indent=2))
