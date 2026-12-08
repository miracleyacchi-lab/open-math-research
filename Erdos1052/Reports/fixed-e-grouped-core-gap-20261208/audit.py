"""Exact arithmetic regressions for grouped compressed gap theorem.
Local prime forests and synthetic arithmetic, NOT a proof of H2 by testing.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import prod, log2
from random import Random
import json
import sympy as sp

rng=Random(1052202612081510)
c=Counter()

def v(n,p):
    assert n>0
    k=0
    while n%p==0:n//=p;k+=1
    return k

@lru_cache(None)
def closure(p):
    if p in (2,5) or not sp.isprime(p):return None
    d=sp.factorint(p+1);h=int(d.pop(2,0));w=int(d.pop(5,0));S={p}
    for q,k in d.items():
        if k!=1:return None
        U=closure(int(q))
        if U is None or S&U:return None
        S.update(U)
    return frozenset(S)

def F(S):return prod((Q(p+1,p) for p in S),start=Q(1))
def phase(X):return Q(5**X,1<<((5**X).bit_length()-1))
def H(S):return sum(v(p+1,2) for p in S)
def W(S):return sum(v(p+1,5) for p in S)
def row(p):
    d=sp.factorint(p+1);h=int(d.pop(2,0));w=int(d.pop(5,0));assert all(k==1 for k in d.values())
    return h,w,tuple(map(int,d))

def make_pieces(S,core,compress):
    assert all(set(row(p)[2])<=core for p in core)
    used={q for p in S for q in row(p)[2]};roots=sorted(S-used)
    # Each piece is a fixed lower subtree, single actual row, or constant pure unary run.
    def visit(p):
        if p in core:return ('core',p)
        h,w,cs=row(p)
        if compress and w==0 and len(cs)==1:
            q=p;run=[]
            while q not in core:
                hh,ww,cc=row(q)
                if hh!=h or ww or len(cc)!=1:break
                run.append(q);q=cc[0]
            if len(run)>=3:
                assert h%2==1 and q%3==1
                return ('run',p,h,len(run)*h,tuple(run),visit(q))
        return ('row',p,h,w,tuple(visit(q) for q in cs))
    pieces=tuple(visit(p) for p in roots)
    def charges(piece):
        if piece[0]=='core':return []
        if piece[0]=='row':return [piece[2]]+sum((charges(x) for x in piece[4]),[])
        return [piece[2],piece[3]]+charges(piece[5])
    z=sum((charges(p) for p in pieces),[])
    return pieces,z

def check(S,core,X,compress=True,actual_a=None):
    S=set(S);core=set(core)
    assert W(S)<=X and F(S)<2
    Y=(5**X).bit_length()-1
    pieces,zs=make_pieces(S,core,compress)
    # Core can contain entire true-root subtrees, none omitted by recursion.
    assert set(zs)<=set(range(1,max(zs,default=0)+1))
    c['representations']+=1
    if actual_a is not None:
        assert actual_a==Y+H(S)
        assert F(S)==phase(X)/(1+Q(1,1<<actual_a))
    for z in sorted(set(zs)):
        active=[];fixed=set();grow_mark=set();grow_input=set();other_errors=Q(0)
        def rec(piece):
            nonlocal other_errors
            typ=piece[0];p=piece[1]
            if typ=='core':
                T=closure(p);assert T<=core
                fixed.update(T)
                return True,F(T),F(T)
            if typ=='row':
                h,w,children=piece[2:]
                cs=[rec(q) for q in children]
                actual=prod((x[1] for x in cs),start=Q(p+1,p))
                stable=h<z and all(x[0] for x in cs)
                if stable:fixed.add(p)
                else:
                    assert p>=2**z-1;grow_mark.add(p)
                limit=prod((x[2] for x in cs),start=Q(p+1,p) if stable else Q(1))
                return stable,actual,limit
            h,y,run,ch=piece[2:];p0=ch[1]
            stable,actual0,limit0=rec(ch);A=1<<h;V=1<<y;D=(A-1)*p0-1
            assert (A-1)*p==V*D+1
            actual=actual0*Q(V*p0,p)
            c['run_telescopes']+=1
            if not stable:
                assert p0>=2**z-1;grow_input.add(p0)
                return False,actual,limit0
            if h>=z:
                assert y>=z;other_errors+=Q(1,(A-1)*p0-1)
                return False,actual,limit0
            if y>=z:
                active.append((p0,h));other_errors+=Q(1,V*D)
                assert D%3==0 and (A-1)%3
                return False,actual,limit0*Q(p0*(A-1),D)
            fixed.update(run)
            return True,actual,limit0*Q(V*p0,p)
        parts=[rec(p) for p in pieces]
        f=prod((x[1] for x in parts),start=Q(1));g=prod((x[2] for x in parts),start=Q(1))
        assert f==F(S)
        assert core<=fixed<=S
        assert all(set(row(p)[2])<=fixed for p in fixed)
        rf=fixed-{q for p in fixed for q in row(p)[2]}
        act={p for p,h in active};assert act<=rf and len(act)==len(active)
        num=prod((1<<h)-1 for p,h in active)
        den=prod(rf-act)*prod(((1<<h)-1)*p-1 for p,h in active)
        assert g==Q((1<<H(fixed))*5**W(fixed)*num,den)
        assert den<=2**(H(fixed)+sum(h for p,h in active))*5**W(fixed)
        A0=Y+H(core)+sum(t for t in zs if t<z)
        assert Y+H(fixed)+sum(h for p,h in active)<=A0
        assert g!=phase(X) and abs(g-phase(X))>=Q(1,1<<A0)
        c['exact_limit_gap_checks']+=1
        if active:c['active_run_limit_checks']+=1
        if z>=3:
            tail=sum((Q(1,p) for p in S if p>1<<(z-1)),Q(0))
            assert tail<=Q(4*(z+X),1<<z)
            # Bound log ratio by rational sum of termwise relative errors.
            err=sum((Q(1,p) for p in grow_mark),Q(0))+sum((Q(1,p-1) for p in grow_input),Q(0))+other_errors
            eps=Q(12*(z+X+1),1<<z)
            assert err<=eps
            if eps<=Q(1,2):
                assert abs(g-f)<=4*eps
                c['small_error_checks']+=1
            c['uniform_tail_checks']+=1
        if actual_a is not None:
            # Use integer comparisons rather than floating logs.
            assert Q(2)**(z-A0)<64*(z+X+1)
            assert z<2*A0+24
            assert Q(2)**(z-A0)<4096*(A0+1)
            c['actual_group_gap_checks']+=1
    if actual_a is not None:
        P=prod(1+m for m in Counter(zs).values())
        # ceil log2 gives a slightly weaker completely integer upper bound.
        assert actual_a<=2*P*(H(core)+Y+12+(P-1).bit_length())
        c['actual_bound_checks']+=1

# Small known exact E controls (not assigned H2). All downward-closed cuts.
for n in (60,87360,146361946186458562560000):
    fs=sp.factorint(n);a=int(fs.pop(2));e=int(fs.pop(5));P=set(map(int,fs));assert all(k==1 for k in fs.values())
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
    D2=set().union(*(closure(int(p)) for p in sp.factorint(2**a+1) if p!=5))
    D5=P-D2;X=e-W(D5)
    L=sorted(D2)
    for mask in range(1<<len(L)):
        core={p for i,p in enumerate(L) if mask>>i&1}
        if any(not set(row(p)[2])<=core for p in core):continue
        for flag in (False,True):check(D2,core,X,flag,a)
        c['genuine_E_cuts']+=1
    c['genuine_E_controls_outside_H2']+=1

# Local genuine prime forests, including explicit pure unary runs of >=3 rows.
# Only local structure is tested, never asserted to satisfy E.
local=[]
for p in map(int,sp.primerange(3,30000)):
    T=closure(p)
    if T and F(T)<2:local.append(T)
for _ in range(350):
    S=set()
    for T in rng.sample(local,4):
        if not S&T and F(S|T)<2:S.update(T)
    if not S:continue
    X=max(1,W(S));l=sorted(S)
    cutoff=rng.choice([0]+l)
    core={p for p in S if p<=cutoff}
    check(S,core,X,True)
    c['local_genuine_forest_controls']+=1

# Find actual long homogeneous runs above a genuine prime tree, not actual E.
found=0
for T in local:
    p=max(T)
    for h in (1,3,5,7,9,11):
        q=p;S=set(T);length=0
        for _ in range(5):
            q=(1<<h)*q-1
            if q==5 or q in S or not sp.isprime(q):break
            S.add(q);length+=1
        if length<3 or F(S)>=2:continue
        X=max(1,W(S));check(S,set(T),X,True)
        found+=1;c['local_long_run_controls']+=1
        if found>=120:break
    if found>=120:break
assert found>0

# Arithmetic for the recurrence and exact threshold implication.
for A in range(2,501):
    X=A//2
    z=2*A+24
    assert 2**(z-A)>64*(z+X+1)
    assert 64*(2*A+25+X)<=4096*(A+1)
    c['threshold_controls']+=1
for _ in range(5000):
    A0=rng.randrange(2,100);A=A0;P=1
    for m in [rng.randrange(1,30) for _ in range(rng.randrange(1,8))]:
        # Exact floor(log2(A+1)), choose a slightly smaller legal z.
        z=A+12+(A+1).bit_length()-1
        if z==A+12 and A==0:z-=1
        A+=m*z;P*=1+m
    assert A<=2*P*(A0+12+(P-1).bit_length())
    c['group_recurrence_controls']+=1
print(json.dumps(dict(sorted(c.items())),indent=2))
