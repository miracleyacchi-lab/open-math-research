#!/usr/bin/env python3
from fractions import Fraction as F
from math import prod
from random import Random
import sympy as sp
import json
r=Random(105204);runs=0;shapes=0;controls=0;peel=0;witness=[]
# For a regular unary run the only possible initial residue determines all later residues.
for q in list(sp.primerange(3,300)):
    for start in range(q):
        seq=[(start-i)%q for i in range(3*q)]
        assert seq[:q].count(0)==1 and seq[:2*q].count(0)==2
        l=next(i for i in range(2*q) if seq[:i+1].count(0)==2)
        assert l<=2*q-1
        assert next(i for i in range(q) if seq[i]==0)<=q-1
        runs+=1
# Check the abstract counting argument, using chains with at most one special q vertex.
for _ in range(6000):
    q=r.choice((3,5,7,11,13,17,19));K=r.randint(0,30);present=bool(r.randrange(2))
    L=r.randint(0,K+int(present));rr=r.randint(1,L) if L else 0
    if not rr:continue
    e=r.randint(L,K+int(present)+L-rr)
    chains=r.randint(0,e);special=r.randrange(chains) if present and chains else -1
    lengths=[r.randint(1,q-1+q*int(i==special)) for i in range(chains)]
    N=e+sum(lengths)
    assert N<=q*e+q*int(present)
    assert N<=2*q*(K+1) and (present or N<=2*q*K)
    shapes+=1
# Exact full-balance controls. All factorizations are checked; no novel solutions claimed.
for U in (60,87360,146361946186458562560000):
    f={int(p):int(e) for p,e in sp.factorint(U).items()}
    assert prod(p**e for p,e in f.items())==U and all(sp.isprime(p) for p in f)
    assert all(e==1 for p,e in f.items() if p not in (2,5))
    P=set(f)-{2,5}; assert f[2]>=1 and f[5]>=1
    assert (2**f[2]+1)*(5**f[5]+1)*prod(p+1 for p in P)==2*U
    def val(x,p):
        e=0
        while x%p==0:x//=p;e+=1
        return e
    children={p:{int(q) for q in sp.factorint(p+1) if q not in (2,5)} for p in P}
    parents={}
    for p,cs in children.items():
        for q in cs: assert q in P and q not in parents and q<p;parents[q]=p
    roots=P-set(parents); D2=set();D5=set()
    def traverse(p,D):
        assert p not in D;D.add(p)
        for q in children[p]:traverse(q,D)
    for p in roots:
        in2=(2**f[2]+1)%p==0;in5=(5**f[5]+1)%p==0;assert in2!=in5
        traverse(p,D2 if in2 else D5)
    assert D2|D5==P and not D2&D5
    X=val(2**f[2]+1,5)+sum(val(p+1,5) for p in D2);Y=sum(val(p+1,2) for p in D5)
    assert 2**Y<5**X<2**(Y+1) and len(D5)<=Y<3*X
    for S in (P,D2,D5):
        for q in sp.primerange(3,101):
            q=int(q);m={p:2**val(p+1,2)*5**val(p+1,5) for p in S}
            K=sum(m[p]%q!=1 for p in S);L=sum(not children[p] for p in S)
            assert L<=K+int(q in S)
            ev={p for p in S if m[p]%q!=1 or len(children[p])!=1}
            reg=S-ev;starts=[p for p in reg if parents.get(p) not in reg];ends=[];seen=set();special=0
            for p in starts:
                seq=[]
                while p in reg:
                    assert p not in seen;seen.add(p);seq.append(p);p=next(iter(children[p]))
                assert p in ev;ends.append(p)
                assert all((seq[i+1]-seq[i])%q==1 for i in range(len(seq)-1))
                special+=int(q in seq);assert len(seq)<=q-1+q*int(q in seq)
            assert seen==reg and len(set(ends))==len(ends) and special<=1
            assert len(S)<=2*q*(K+1) and (q in S or len(S)<=2*q*K)
            controls+=1
    bs=sorted(p**e for p,e in f.items());s=len(bs);A=F(1);B=1
    for i,b in enumerate(bs):
        assert 2-A>=F(1,B);assert 2-A<=F(2*s,b)
        assert b<=2*s*B and b<=(2*s)**(2**i)
        A*=F(b+1,b);B*=b;peel+=1
    assert A==2 and B==U
    assert max(f[2],f[5])<2**(s-1)*(2*s).bit_length()
    witness.append([str(U),len(P),len(D2),len(D5),X,Y])
print(json.dumps(dict(residue_runs=runs,abstract_shape_controls=shapes,actual_forest_modulus_controls=controls,rational_peeling_controls=peel,known_balances=witness,negative_repeated_zero_without_distinctness=True),indent=2))
