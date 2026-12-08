"""Exact deterministic regression of edit identities; synthetic labels are not H2 witnesses."""
import json, random
from math import prod
rng=random.Random(1052)
def val(t):
    m, kids=t
    return m*prod(map(val,kids))-1

def paths(t):
    yield ()
    for i,k in enumerate(t[1]):
        for p in paths(k): yield (i,)+p

def at(t,p):
    for i in p: t=t[1][i]
    return t

def edit(t,p,f):
    if not p: return f(t)
    i,*tail=p
    kids=list(t[1]);kids[i]=edit(kids[i],tail,f)
    return (t[0],tuple(kids))

def tree(depth=0,pure=False):
    n=rng.randrange(3) if depth<3 else 0
    m=2**rng.randrange(2,5) if n==0 else 2**rng.randrange(1,5)
    if not pure: m*=5**rng.randrange(3)
    return (m,tuple(tree(depth+1,pure) for _ in range(n)))

def mulprod(t):return t[0]*prod(map(mulprod,t[1]))
def rootprod(F):return prod(map(val,F))
counts=dict(edits=0,unit=0,safe=0,grafts=0,raises=0,negative_surplus=0,sequences=0,all_safe_sequences=0,unit_equalities=0,cofactor_checks=0)
for run in range(1200):
    F=[tree() for _ in range(rng.randrange(1,4))]
    R0=rootprod(F);T=1;weighted=0;allsafe=True
    for j in range(6):
        idx=rng.randrange(len(F)); old=F[idx];p=rng.choice(list(paths(old)));q=val(at(old,p));R=rootprod(F);B=prod(val(x) for i,x in enumerate(F) if i!=idx)
        kind=rng.randrange(4)
        if kind==0:
            t=2 if run%2 else 2**rng.randrange(1,6)
            changed=edit(old,p,lambda x:(t,(x,)));d=1;anc=p
            safe=(B>=t-1 if not p else at(old,p[:-1])[0]*prod(val(x) for i,x in enumerate(at(old,p[:-1])[1]) if i!=p[-1])>=2*t-2)
            if t==2: counts['unit']+=1;assert safe
        elif kind==1:
            sub=tree(pure=True);t=mulprod(sub);r=val(sub);assert 0<r<t
            changed=edit(old,p,lambda x:(x[0],x[1]+(sub,)));d=(q+1)*(t-r)-(t-1);anc=p
            safe=(q+1)*(t-r)>=2*(t-1);counts['grafts']+=1
        elif kind==2:
            sub=tree(pure=True);t=mulprod(sub);r=val(sub);assert 0<r<t
            D=R*(t-r);safe=D>=t-1;F.append(sub);changed=None;counts['grafts']+=1
        else:
            t=2**rng.randrange(1,5);changed=edit(old,p,lambda x:(t*x[0],x[1]));d=1-t;anc=p;safe=False;counts['raises']+=1
        if changed is not None:
            while anc:
                par=at(old,anc[:-1]);M=par[0]*prod(val(x) for i,x in enumerate(par[1]) if i!=anc[-1]);d=M*d-(t-1);anc=anc[:-1]
            D=B*d;F[idx]=changed
            if kind==0 and t==2 and D==1:
                counts['unit_equalities']+=1;assert B==1
                for l in range(len(p)):
                    par=at(old,p[:l]);assert par[0]==2 and len(par[1])==1
        assert D==t*R-rootprod(F)
        if safe:assert D>=t-1;counts['safe']+=1
        if D<t-1:counts['negative_surplus']+=1
        weighted=t*weighted+D;T*=t;allsafe &= safe;counts['edits']+=1
    assert T*R0-rootprod(F)==weighted
    if allsafe: assert weighted>=T-1;counts['all_safe_sequences']+=1
    counts['sequences']+=1
# independent scalar check of exact source defect and incompatible safe bound
for a in range(1,80):
    for c in range(3):
        R0,rem=divmod(2**a+1,5**c)
        if rem:continue
        for k in range(1,31):
            T=2**k;R1,rem=divmod(2**(a+k)+1,5**c)
            if rem:continue
            assert 5**c*(T*R0-R1)==T-1
            assert (T*R0-R1>=T-1)==(c==0)
            counts['cofactor_checks']+=1
print(json.dumps(counts,sort_keys=True))
