from itertools import product
from math import prod
from collections import Counter

def factor(x):
    out={}; p=2
    while p*p<=x:
        while x%p==0: out[p]=out.get(p,0)+1; x//=p
        p+=1
    if x>1: out[x]=out.get(x,0)+1
    return out

def test():
    c=Counter()
    tab={1:(1,2),2:(3,0),3:(0,3)}
    for q in range(1,15,3):
        if q%5 not in (1,2,3): continue
        for h in range(1,5):
            p=(2**h*q-1)%15
            if p%3==1 and p%5 in (1,2,3):
                assert h in (1,3) and p%5==tab[q%5][h//2]
            c['CRT transitions']+=1
    for length in range(13):
        for word in product((2,8),repeat=length):
            for start in (1,2,3):
                x=start; states=[x]
                for m in word:
                    x=(m*x-1)%5
                    if x not in (1,2,3): break
                    states.append(x)
                else:
                    assert states==sorted(states) and states.count(2)<=1
                    if max((len(list(g)) for k,g in __import__('itertools').groupby(zip(states[1:],word),key=lambda z:z==(3,8)) if k),default=0)>6: continue
                    assert sum(m==8 for m in word)<=7
                    c['admissible abstract paths']+=1
    for x in range(7):
        assert any((x-j)%7==0 for j in range(1,8)); c['mod7']+=1
    for n in (6,60,90,87360,146361946186458562560000):
        fs=factor(n); S={2}|{p for p,e in fs.items() if e>1}; P=set(fs)-S
        assert prod(p**e+1 for p,e in fs.items())==2*n
        children={p:set(factor(p+1))&P for p in P}
        src={s:set(factor(s**fs[s]+1))&P for s in S}
        seen=set()
        def visit(p):
            assert p not in seen; seen.add(p)
            return {p}.union(*(visit(q) for q in children[p]))
        def counts(U):
            L=sum(not children[p] for p in U)
            sm={p:prod(r**w for r,w in factor(p+1).items() if r in S) for p in U}
            K=sum(bool(children[p]) and sm[p]!=2 for p in U)
            B=sum(bool(children[p]) and (sm[p]%32==0 or sm[p]//(sm[p]&-sm[p])>1) for p in U)
            assert B<=K<=17*L+9*B+(18 if S=={2,5} else 36)
            c['actual forest counts']+=1
        for s in S: counts(set().union(*(visit(p) for p in src[s])))
        assert seen==P; counts(P)
    return c
if __name__=='__main__': print(dict(test()))
