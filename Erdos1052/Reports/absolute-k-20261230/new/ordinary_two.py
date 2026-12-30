"""Exact rational tests for the initial ordinary paths. Run with python3 -B."""
from fractions import Fraction as F
from itertools import combinations
from math import prod
from collections import Counter
from functools import lru_cache
from ordinary import Q, sieve, tails, repeat_upper

if not __debug__:
    raise SystemExit("assertions required")

cut = 431
branch = 43
ok = sieve(cut**2 + 1024)
ps = [p for p in range(3,cut+1) if ok[p]]
all11 = tails(262144,20)[0]
assert all11 == 9738353610849
large = F(all11-sum(repeat_upper(p) for p in ps if p>=11),Q)
assert 0 <= large < 1

def exp_upper(t):
    assert 0 <= t < 1
    return 1+t+t*t/(2*(1-t))

def score(xs):
    return prod((F(x+1,x) for x in xs),start=F(1))

binary = F(2049,2048)
upper11 = F(138,125)
assert exp_upper(F(all11,Q)) < upper11
one_rows = [F(4,3)*F(32,25)*F(50,49), F(8,5)*F(50,49),
            F(4,3)*F(4,3), F(10,9)*F(32,25)*F(50,49)*F(6,5)]
assert max(one_rows)*binary*upper11 < F(197,100)
assert F(197,100)*(1+F(2,132))<2
print("Upper bound with at most one ordinary start:",max(one_rows)*binary*upper11,"< 197/100")
print("Integer log bound for repeated bases >=11:",all11,"/",Q)

def chains():
    # Smallest to largest, not the order of the arrows.
    for p in ps:
        if p>131:break
        t=p
        seq=()
        while ok[t]:
            seq+=(t,)
            yield seq
            t=2*t-1

@lru_cache(None)
def val(x,p):
    k=0
    while x%p==0:
        k+=1
        x//=p
    return k

def compatible(rows):
    # The only specified exponents are 1 and 2.
    return all(sum(val(x+1,p) for x in rows.values()) <= (1 if p==t else 2)
               for p,t in rows.items())

@lru_cache(None)
def options(p):
    t=p*p
    rows={p:t}
    opts=[rows]
    while t%4==1:
        t=(t+1)//2
        if t in rows or not ok[t]:break
        rows=rows | {t:t}
        opts.append(rows)
    return opts

def high(p):
    return F(28,27) if p==3 else 1+F(4*(p+1),p**4)

def admissible(p,rows,forbidden):
    for op in options(p):
        if rows.keys() & op.keys() or forbidden.intersection(op.values()):continue
        if compatible(rows | op):yield op

def upper_at(p,rows,forbidden):
    if p in rows:return F(1)
    return max([high(p)]+[score(op.values()) for op in admissible(p,rows,forbidden)])

def coarse(rows):
    # Account for 3 -> 5, and 5 -> 13 -> 7, without
    # counting a successor a second time as a repeated base.
    t=1 if 3 in rows else F(10,9)
    f=1 if 5 in rows else F(26,25) if 13 in rows else F(28,25)
    g=1 if 7 in rows else F(50,49)
    small=max(t*f*g, F(4,3)*g if not {3,5}&rows.keys() else 1,
              t*F(32,25) if not {5,7,13}&rows.keys() else 1)
    removed=sum(repeat_upper(p) for p in rows if p>=11)
    assert all(p<2**20 for p in rows)
    return score(rows.values())*small*exp_upper(F(all11-removed,Q))*binary

C=Counter()
survivors={}
initial=list(chains())
for a,b in combinations(initial,2):
    C["pairs"]+=1
    rows={p:p for p in a+b}
    forbidden={2*a[-1]-1,2*b[-1]-1}
    if len(rows)<len(a+b) or forbidden.intersection(rows.values()):continue
    if not compatible(rows) or score(rows.values())>=2:continue
    if coarse(rows)<2:continue
    C["coarse"]+=1
    def visit(D,k,h):
        C["nodes"]+=1
        exact=score(D.values())
        if exact>=2:return
        bound=exact*h*binary*exp_upper(large)
        for p in ps[k:]:
            bound*=upper_at(p,D,forbidden)
        if bound<2:return
        p=ps[k]
        if p>branch:
            C["frontier"]+=1
            survivors.setdefault((a,b),[]).append(frozenset(D.items()))
            return
        if p in D:
            visit(D,k+1,h)
        else:
            visit(D,k+1,h*high(p))
            for op in admissible(p,D,forbidden):
                visit(D|op,k+1,h)
    visit(rows,0,F(1))

print("chains",len(initial),dict(C))
for pair,frontier in sorted(survivors.items()):
    common=dict(frozenset.intersection(*frontier))
    print("pair",pair,"leaves",len(frontier),"forced",sorted(common.items()))
assert set(survivors)=={((3,), (19,37,73)), ((3,5), (7,13))}
print("PASS. The surviving pairs are necessary patterns, not new solutions.")
