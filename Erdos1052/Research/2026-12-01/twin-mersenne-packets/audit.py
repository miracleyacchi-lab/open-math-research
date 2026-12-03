#!/usr/bin/env python3
"""Exact finite prefix, polynomial sign and Mersenne-core certificates."""
from fractions import Fraction as Q
from math import isqrt, prod, comb
import json

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def odd_factors(n):
    while n%2==0:n//=2
    out=[]
    for q in range(3,isqrt(n)+1,2):
        while n%q==0:
            out.append(q);n//=q
    if n>1:out.append(n)
    return out

def prefix():
    H=1000;D={};C={};F={}
    for p in range(7,H+1):
        if p%3!=1 or (p+1)%5==0 or not prime(p):continue
        c=odd_factors(p+1)
        if len(c)!=len(set(c)) or any(q not in D for q in c):continue
        u={p}
        for q in c:
            if u&D[q]:break
            u|=D[q]
        else:
            C[p]=c;D[p]=u;F[p]=prod((Q(v+1,v) for v in u),start=Q(1))
    keys=sorted(D);res=[]
    for T in (Q(5,4),Q(16,13)):
        count=0;best=Q(0);best_roots=None
        def rec(i,U,R,f):
            nonlocal count,best,best_roots
            count+=1
            cap=f*Q(501,500)**len(R)*Q(768,767)
            if cap>best:best=cap;best_roots=list(R)
            for j in range(i,len(keys)):
                p=keys[j]
                if D[p]&U or f*F[p]>=T:continue
                rec(j+1,U|D[p],R+[p],f*F[p])
        rec(0,set(),[],Q(1))
        floor=T*Q(959,960)
        assert best<floor
        res.append(dict(target=str(T),prefixes=count,max_upper=str(best),max_roots=best_roots,target_floor=str(floor)))
    return dict(cutoff=H,vertices=C,targets=res)

# Numerators in ascending coefficient order of L-U, after denominator clearing.
POLYS={
 'u_ge_b1':(4,[0,-39,42]),
 'second_leaf':(64,[-21,259,-56,-315,44]),
 'first_parent':(1024,[4,-211,917,-216,-1129,212]),
 'second_parent':(1024,[105,-5747,34020,-3241,-37156,1600]),
 'second_parent_not_root':(1024,[63,-3381,17164,-959,-18060,128]),
 'second_parent_large_step':(1024,[1029,-55111,274932,-14021,-287924,704]),
}
def polynomial_certificates():
    out={}
    for name,(base,a) in POLYS.items():
        b=[sum(a[i]*comb(i,j)*base**(i-j) for i in range(j,len(a))) for j in range(len(a))]
        assert all(z>0 for z in b)
        out[name]=dict(base=base,coefficients=a,shifted=b)
    return out

def ll(p):
    assert prime(p) and p>=3
    m=(1<<p)-1;s=4
    for _ in range(p-2):s=(s*s-2)%m
    return s

def core_certificates(limit=4095):
    rows=[];counts={};mersennes=[]
    for c in range(3,limit+1,2):
        r,t=2*c+1,2*c+3
        if not prime(r) or not prime(t):
            z=r if not prime(r) else t
            divisor=next(i for i in range(2,isqrt(z)+1) if z%i==0)
            row=dict(c=c,kind='exponent_composite',exponent=z,divisor=divisor)
        else:
            z=ll(r)
            if z:row=dict(c=c,kind='LL_nonzero',exponent=r,residue=hex(z))
            else:
                mersennes.append(r);z=ll(t)
                if z:row=dict(c=c,kind='LL_nonzero',exponent=t,residue=hex(z))
                else:row=dict(c=c,kind='both_prime')
        counts[row['kind']]=counts.get(row['kind'],0)+1;rows.append(row)
    assert not counts.get('both_prime')
    return dict(limit=limit,counts=counts,first_prime_exponents_among_twin_exponents=mersennes,rows=rows)

if __name__=='__main__':
    print(json.dumps(dict(prefix=prefix(),polynomials=polynomial_certificates(),cores=core_certificates()),sort_keys=True,indent=2))
