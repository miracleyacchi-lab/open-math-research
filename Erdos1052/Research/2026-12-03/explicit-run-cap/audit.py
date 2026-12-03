#!/usr/bin/env python3
"""Exact controls for the explicit run cap; not a substitute for its proof."""
from fractions import Fraction as F
from math import isqrt, prod, gcd
import json

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def factor25(n):
    h=t=0
    while n%2==0:n//=2;h+=1
    while n%5==0:n//=5;t+=1
    return h,t,n

def children(p):
    h,t,n=factor25(p+1)
    c=[]
    for q in range(3,isqrt(n)+1,2):
        if n%q==0:
            if not prime(q):raise AssertionError
            n//=q;c.append(q)
            if n%q==0:return None
    if n>1:c.append(n)
    return tuple(c),2**h*5**t

def forest(ps):
    roots=set();states=[(1,1,F(1),(),1)]; L=S=0; prior_unary=None; runs=0
    for p in ps:
        z=children(p)
        if z is None:return None
        ch,m=z
        if not set(ch)<=roots:return None
        R,N,f,_,_=states[-1]
        C=prod(ch); assert R%C==0
        roots.difference_update(ch);roots.add(p)
        R1=R//C*p;N1=N*m;f1=f*F(p+1,p)
        assert R1==prod(roots) and f1==F(N1,R1)
        if len(ch)==0:L+=1
        if len(ch)==1:
            if prior_unary is None or ch[0]!=prior_unary:
                runs+=1
                if prior_unary is not None:S+=1
            prior_unary=p
        else:prior_unary=None
        states.append((R1,N1,f1,ch,m))
    return states,L,S,runs

def val(n,p):
    k=0
    while n%p==0:n//=p;k+=1
    return k

def smooth(limit,mixed):
    result=[];a=2
    while a<=limit:
        b=a
        while b<=limit:
            result.append(b)
            if not mixed:break
            b*=5
        a*=2
    return sorted(result)

def main():
    primes=[p for p in range(3,44,2) if p!=5 and prime(p)]
    targets=[F(2),F(5,4),F(25,16),F(125,64),F(50,26),F(250,126)]
    z=dict(forests=0,target_cases=0,prefixes=0,unary_steps=0,prunes=0,unpruned_steps=0,
           predecessor_states=0,predecessor_edges=0,cycles=0,affine_returns=0,block_checks=0)
    for mask in range(1<<len(primes)):
        ps=[p for i,p in enumerate(primes) if mask>>i&1]
        out=forest(ps)
        if out is None:continue
        states,L,S,runs=out;J=L+S
        z['forests']+=1
        assert runs<=S+2*L and runs+sum(len(st[3])!=1 for st in states[1:])<=4*J
        if not ps:continue
        assert all(len(st[3])!=1 or st[4]>=2 for st in states[1:])
        for T in targets:
            if states[-1][2]>=T:continue
            A,B=T.numerator,T.denominator
            z['target_cases']+=1
            for i,(R,N,f,ch,m) in enumerate(states):
                assert F(A*R-B*N,B*R)==T-f>0
                z['prefixes']+=1
                if i==len(ps):break
                q=ps[i];r=A*R-B*N
                g=T-f
                if q-1>4*T*J/g:
                    assert states[-1][2]-f<g/2
                    z['prunes']+=1;break
                z['unpruned_steps']+=1
                assert q<=1+4*A*J*R
                if i:
                    assert r*ps[i-1]<=4*A*J*R
                Rn,Nn,fn,chn,mn=states[i+1]
                rn=A*Rn-B*Nn
                if len(chn)==1:
                    Q=R//chn[0]
                    assert rn+A*Q==mn*r
                    z['unary_steps']+=1
                # Check generic block bound using max label of previous prefix.
                P=max(2,ps[i-1] if i else 1)
                assert R<=P**J and q<=1+4*A*J*P**J
                z['block_checks']+=1
    # Check complete predecessor graphs (including all composite residue states).
    for c in range(1,81):
        D=4*c;M=D+c
        for mixed in (False,True):
            a=val(c,2);b=val(c,5)
            states=[r for r in range(1,D+1) if val(r,2)==a and (not mixed or val(r,5)==b)]
            st=set(states);pred={};edge={}
            z['predecessor_states']+=len(states)
            for r in states:
                for m in smooth(M,mixed):
                    s=m*r-c
                    if s not in st:continue
                    assert s not in pred or pred[s]==r
                    pred[s]=r;edge[(r,s)]=m
                    assert val(s+c,2)-a==val(m,2)
                    if mixed:assert val(s+c,5)-b==val(m,5)
                    z['predecessor_edges']+=1
            visited=set()
            for r in states:
                path=[];pos={};v=r
                while v in pred and v not in visited and v not in pos:
                    pos[v]=len(path);path.append(v);v=pred[v]
                if v in pos:
                    cyc=list(reversed(path[pos[v]:]));z['cycles']+=1
                    ms=[edge[(cyc[i],cyc[(i+1)%len(cyc)])] for i in range(len(cyc))]
                    for p in (3,7,11,13,17,19,23,31):
                        residue=0
                        for k in range(1,p+1):
                            for m in ms:residue=(m*residue-1)%p
                            if residue==0:break
                        else:raise AssertionError('affine permutation did not return')
                        z['affine_returns']+=1
                visited.update(path)
    print(json.dumps(z,sort_keys=True,indent=2))
if __name__=='__main__':main()
