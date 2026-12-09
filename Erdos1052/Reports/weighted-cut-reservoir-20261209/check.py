#!/usr/bin/env python3
"""Exact regressions for arbitrary-residue and layered weighted cuts."""
from dataclasses import dataclass
from math import prod
from random import Random
from itertools import combinations
from collections import Counter
from sympy import isprime

rng = Random(105220261209)
C = Counter()

def mobius(a,n,sign,p):
    a = a[:]
    for i in range(n):
        d = 1 << i
        for j in range(0, len(a), 2*d):
            for s in range(j,j+d): a[s+d]=(a[s+d]+sign*a[s])%p
    return a

def polynomial_controls():
    # Fix some heavy variables before making the residual degree check.
    for _ in range(100):
        n=11; free=9; k=1+rng.randrange(2); M=5**k
        a=[0]*(1<<n)
        for i in range(n): a[1<<i]=rng.randrange(1,M,1)
        for i in range(free):
            while a[1<<i]%5==0: a[1<<i]=rng.randrange(1,M)
        if k==2:
            for i,j in combinations(range(n),2): a[(1<<i)|(1<<j)]=5*rng.randrange(5)
        f=mobius(a,n,1,M)
        # For k=1, free=9 exactly the parity threshold. Fix 2 variables.
        for fixed in range(4):
            vals=f[fixed<<free:(fixed+1)<<free]
            for t in range(M):
                b=mobius([int(v==t) for v in vals],free,-1,5)
                assert all(not v or s.bit_count()<=M-1 for s,v in enumerate(b))
                if k==1:
                    for I in combinations(range(free),M-1):
                        mask=sum(1<<i for i in I)
                        assert b[mask]==prod(a[1<<i] for i in I)%5
                        C['top_coefficients']+=1
                    for parity in (0,1):
                        assert any(v==t and s.bit_count()%2==parity for s,v in enumerate(vals))
                        C['all_residue_parities']+=1
                C['indicator_checks']+=1
    # Exact sharp threshold controls (linear examples).
    for M in (5,25,125):
        assert {i%M for i in range(M-1)}==set(range(M-1))
        for i in range(M):
            for j in range(M):
                if (i-j)%M==0: assert (i+j)%2==0
                C['sharpness_controls']+=1

@dataclass(frozen=True)
class Node:
    w:int
    h:int
    kids:tuple=()
    idx:int=-1
    @property
    def p(self): return 2**self.w*5**self.h*prod(q.p for q in self.kids)-1
    @property
    def M(self): return 2**self.w*5**self.h
    def charges(self):
        z=[q.charges() for q in self.kids]
        return self.w+sum(x[0] for x in z),self.h+sum(x[1] for x in z)

def info(roots,c):
    out={}
    def rec(q,w,h,root):
        assert q.p>1 and q.p%2 and q.p%5
        w+=q.w; h+=q.h
        if q.idx>=0:
            W,H=q.charges(); out[q.idx]=(w,h+c,2**(W-1+root)*5**H,q.M)
        else:
            for x in q.kids: rec(x,w,h,False)
    for q in roots: rec(q,0,0,True)
    return out

def eval_forest(roots,c,values,mod=None):
    def rec(q):
        z=values[q.idx] if q.idx in values else q.M*prod(rec(x) for x in q.kids)-1
        return z if mod is None else z%mod
    z=5**c*prod(rec(q) for q in roots)
    return z if mod is None else z%mod

def merge(A,B,mod):
    D={}
    for (a,x),u in A.items():
        for (b,y),v in B.items(): D.setdefault((a*b%mod,x^y),u|v)
    return D

def adjust(roots,c,values,opts,mod,target,parity=None):
    # Independent dynamic program over product trees; each state keeps an actual assignment.
    def rec(q):
        if q.idx in opts:
            return {(v%mod,int(v<0)): b<<q.idx for b,v in enumerate(opts[q.idx])}
        if q.idx in values:
            v=values[q.idx]; return {(v%mod,int(v<0)):0}
        A={(1,0):0}
        for x in q.kids: A=merge(A,rec(x),mod)
        D={}
        for (v,p),mask in A.items(): D.setdefault(((q.M*v-1)%mod,p),mask)
        return D
    A={(5**c%mod,0):0}
    for q in roots: A=merge(A,rec(q),mod)
    keys=[(target%mod,p) for p in (0,1) if (parity is None or p==parity) and (target%mod,p) in A]
    assert keys,(mod,target,parity,len(A))
    mask=A[keys[0]]
    for i,ab in opts.items(): values[i]=ab[(mask>>i)&1]
    assert eval_forest(roots,c,values,mod)==target%mod
    C['digit_blocks']+=1

def run_plan(roots,c,blocks,mode,spare=False,all_targets=False):
    data=info(roots,c); ids=sorted(data); S=min(x[0] for x in data.values()); T=min(x[1] for x in data.values())
    Q=eval_forest(roots,c,{})
    W=sum(q.charges()[0] for q in roots); H=c+sum(q.charges()[1] for q in roots)
    cap=2**W*5**H; B=2**S*5**T; K=sum(blocks); P=5**K
    r0=Q%B
    actual={}
    def scan(q):
        if q.idx>=0: actual[q.idx]=q.p
        else:
            for x in q.kids: scan(x)
    for q in roots: scan(q)
    assert set(actual)==set(ids)
    # Reserve the lowest cost at each exact precision; all other marks forced cut.
    reserve=[]; offset=0; groups=[]
    positive=None
    if mode=='replace' and len(ids)%2==0:
        positive=min(ids,key=lambda i:data[i][3])
    for j,k in enumerate(blocks):
        t=T+offset; m=5**k-1
        if mode=='omit' and not spare and j==len(blocks)-1: m=2*5**k-1
        candidates=sorted((i for i in ids if data[i][1]==t),key=lambda i:(data[i][2 if mode=='omit' else 3],i))
        assert len(candidates)>=m
        group=candidates[:m]; groups.append((t,k,group)); reserve+=group; offset+=k
    high=None
    if spare:
        high=min((i for i in ids if data[i][1]>=T+K),key=lambda i:data[i][2]); reserve.append(high)
    if mode=='omit':
        best=prod(data[i][2] for i in set(ids)-set(reserve))
        worst=prod(sorted(x[2] for x in data.values())[:len(ids)-len(reserve)])
        assert best>=worst
        C['strict_weight_improvements']+=int(best>worst)
    targets=[r0] if not all_targets else [r0+j*B for j in range(P)]
    for target in targets:
        values={i:-1 for i in ids}
        if positive is not None: values[positive]=data[positive][3]-1
        for j,(t,k,group) in enumerate(groups):
            if mode=='omit': opts={i:(actual[i],-1) for i in group}
            else:
                opts={i:(values[i],values[i]+(-1 if values[i]<0 else 1)*data[i][3]) for i in group}
            parity=1 if mode=='omit' and not spare and j==len(groups)-1 else None
            adjust(roots,c,values,opts,5**(t+k),target,parity)
        if high is not None and sum(v<0 for v in values.values())%2==0: values[high]=actual[high]
        R=eval_forest(roots,c,values)
        assert R<0 and (R-target)%(B*P)==0
        if mode=='omit':
            selected={i for i,v in values.items() if v<0}
            assert set(ids)-set(reserve)<=selected
            assert (-R)*prod(data[i][2] for i in selected)<=cap
            if target==r0:
                assert (P-1)*B*prod(data[i][2] for i in set(ids)-set(reserve))<cap
        else:
            # All marks removed, all their replacement labels are odd units modulo 5.
            assert all(v%2 and v%5 and (v-actual[i])%data[i][3]==0 for i,v in values.items())
            assert (-R)*prod(data[i][2] for i in ids)<=cap*prod(abs(v) for v in values.values())
            cost=(1 if positive is None else data[positive][3]-1)*prod(1+data[i][3] for i in reserve)
            assert prod(abs(v) for v in values.values())<=cost
            if target==r0: assert (P-1)*B*prod(data[i][2] for i in ids)<cap*cost
        C[mode+'_target_checks']+=1
    C[mode+'_plans']+=1

def synthetic(counts):
    L=[]; i=0
    for h,n in enumerate(counts,1):
        for j in range(n):
            # Some heavy cut subtrees, not merely leaves. Every original label is a unit mod 10.
            kids=() if j%3 else (Node(2+j%5,1+j%3,(Node(3,2),)),)
            L.append(Node(1+i%7,h,kids,i)); i+=1
    # All cut vertices have exactly two strict ancestors of five-height 1.
    return [Node(2,1,tuple(Node(1,1,tuple(L[j:j+3])) for j in range(i,min(i+12,len(L)),3))) for i in range(0,len(L),12)]

def coefficient_controls():
    roots=synthetic([3,3,3]); n=9
    for c in (0,1,2):
        data=info(roots,c)
        for replace in (False,True):
            values=[]
            for mask in range(1<<n):
                cuts={i:(-1-data[i][3]*int(bool(mask>>i&1))) for i in range(n)} if replace else {i:-1 for i in range(n) if mask>>i&1}
                values.append(eval_forest(roots,c,cuts))
            for i in range(n):
                for mask in range(1<<n):
                    if mask>>i&1: values[mask]-=values[mask^(1<<i)]
            for mask in range(1,1<<n):
                t=max(data[i][1] for i in range(n) if mask>>i&1)
                assert values[mask]%5**(t+mask.bit_count()-1)==0
                if mask.bit_count()==1: assert values[mask]%5**(t+1)!=0
                C['heterogeneous_coefficient_checks']+=1

def staircase_controls():
    for seq in ('5252','2525','5252525252','222555222','555222555'):
        # The marks share two ancestor layers. Reserve exactly one mark for a
        # binary digit or four for a five-adic digit, with the other precision
        # at least its already attained value.
        sw=sh=1; L=[]; groups=[]
        for b in seq:
            group=[]
            for j in range(1 if b=='2' else 4):
                i=len(L); group.append(i)
                L.append(Node(sw,sh,(Node(2+j,1+j),) if i%3==0 else (),i))
            groups.append(group)
            if b=='2': sw+=1
            else: sh+=1
        for j in range(3): L.append(Node(sw+j,sh+j,(Node(3,3),),len(L)))
        roots=[Node(1,1,tuple(Node(1,1,tuple(L[j:j+3])) for j in range(i,min(i+12,len(L)),3))) for i in range(0,len(L),12)]
        for c in (0,1,2):
            D=info(roots,c); S=min(x[0] for x in D.values()); T=min(x[1] for x in D.values())
            B=2**S*5**T; M=2**seq.count('2')*5**seq.count('5')
            Q=eval_forest(roots,c,{}); r0=Q%B
            cap=2**sum(q.charges()[0] for q in roots)*5**(c+sum(q.charges()[1] for q in roots))
            ids=sorted(D); pos=None if len(ids)%2 else min(ids,key=lambda i:D[i][3]); reserve=sum(groups,[])
            targets=[r0+j*B for j in (range(M) if M<=100 else [0,1,M//2,M-1])]
            for target in targets:
                values={i:-1 for i in ids}
                if pos is not None: values[pos]=D[pos][3]-1
                s,t=S,T
                for b,group in zip(seq,groups):
                    if b=='2':
                        assert len(group)==1 and all(D[i][0]==s and D[i][1]>=t for i in group)
                        s+=1; mod=2**s
                    else:
                        assert len(group)==4 and all(D[i][1]==t and D[i][0]>=s for i in group)
                        t+=1; mod=5**t
                    opts={i:(values[i],values[i]+(-1 if values[i]<0 else 1)*D[i][3]) for i in group}
                    adjust(roots,c,values,opts,mod,target)
                    assert (eval_forest(roots,c,values)-target)%(2**s*5**t)==0
                    C['staircase_steps']+=1
                R=eval_forest(roots,c,values)
                assert R<0 and (R-target)%(B*M)==0
                cost=(1 if pos is None else D[pos][3]-1)*prod(1+D[i][3] for i in reserve)
                mass=prod(D[i][2] for i in ids)
                assert (-R)*mass<=cap*prod(abs(v) for v in values.values())<=cap*cost
                if target==r0: assert (M-1)*B*mass<cap*cost
                C['staircase_targets']+=1
            C['staircase_plans']+=1

def forest_controls():
    for c in (0,1,2):
        roots=synthetic([12,12,3]); run_plan(roots,c,[1,1],'omit',all_targets=True); run_plan(roots,c,[1,1],'omit',spare=True,all_targets=True)
        run_plan(roots,c,[1,1],'replace',all_targets=True)
        roots=synthetic([54,6]); run_plan(roots,c,[2],'omit',all_targets=True); run_plan(roots,c,[2],'replace',all_targets=True)
        roots=synthetic([5]*7+[10]); run_plan(roots,c,[1]*8,'omit'); run_plan(roots,c,[1]*8,'replace')
        # Even number of marks requires one prescribed positive replacement.
        roots=synthetic([6,6]); run_plan(roots,c,[1,1],'replace',all_targets=True)
    # Genuine distinct prime-leaf forests (not required to be full source quotients).
    candidates={h:[] for h in (1,2,4)}
    i=0
    for h in candidates:
        for w in range(1,64):
            p=2**w*5**h-1
            if 1000<p<2**64 and isprime(p): candidates[h].append(Node(w,h,(),i)); i+=1
    roots=candidates[1]+candidates[2]+candidates[4]
    assert len(roots)==len({q.p for q in roots})
    run_plan(roots,0,[1,1],'omit',spare=True,all_targets=True)
    run_plan(roots,0,[1,1],'replace',all_targets=True)
    C['prime_leaf_forests']+=1

if __name__=='__main__':
    polynomial_controls(); coefficient_controls(); forest_controls(); staircase_controls()
    for k,v in sorted(C.items()): print(k,v)
    print('PASS')
