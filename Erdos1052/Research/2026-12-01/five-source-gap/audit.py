#!/usr/bin/env python3
"""Exact gap tests for the five-source forest; no primality assumptions for controls."""
import json
import random
from math import prod


def v5(n):
    assert n != 0
    n = abs(n)
    t = 0
    while n % 5 == 0:
        n //= 5
        t += 1
    return t


def logfloor(n, b):
    k = 0
    while n >= b:
        n //= b
        k += 1
    return k


def evaluate(parents, hs, ts, cut=frozenset()):
    # Parent indices strictly larger than child indices. None denotes a root.
    vals = []
    ch = [[] for _ in parents]
    roots = []
    for i, p in enumerate(parents):
        if p is None:
            roots.append(i)
        else:
            assert i < p < len(parents)
            ch[p].append(i)
    for i in range(len(parents)):
        vals.append(-1 if i in cut else 2**hs[i] * 5**ts[i] * prod(vals[j] for j in ch[i]) - 1)
    return prod(vals[i] for i in roots)


def check(parents, hs, ts):
    H, W = sum(hs), sum(ts)
    P = evaluate(parents, hs, ts)
    e = v5(2*P-1)
    B = prod(2**h+1 for h in hs)
    c = logfloor(2*B+1, 5)
    assert c <= logfloor(2*3**H+1, 5) <= H
    idx = sorted(range(len(ts)), key=ts.__getitem__)
    S, smallB = 0, 1
    checked = conditional = 0
    for k,i in enumerate(idx):
        T = ts[i]
        R = 2*evaluate(parents, hs, ts, frozenset(idx[k:]))-1
        assert R != 0 and (2*P-1-R) % 5**T == 0
        assert abs(R) <= (2*smallB+1)*5**S
        if T <= e:
            assert T <= S+logfloor(2*smallB+1, 5)
            conditional += 1
        S += T
        smallB *= 2**hs[i]+1
        checked += 1
    if e > W:
        J = sum(t>0 for t in ts)
        assert J < len(ts)
        assert W <= c*(2**J-1)
    return checked, conditional, int(e>W)


def exact_forest(e):
    # Use only exact factorizations via trial division; limit input range separately.
    def factor(n):
        ans = []
        d = 2
        while d*d <= n:
            while n % d == 0:
                ans.append(d)
                n //= d
            d = 3 if d == 2 else d+2
        if n > 1:
            ans.append(n)
        return ans
    def visit(p):
        if p in seen:
            raise ValueError('duplicate ordinary supply')
        seen.add(p)
        fs = factor(p+1)
        children = [visit(q) for q in fs if q not in (2,5)]
        i = len(parents)
        parents.append(None)
        hs.append(fs.count(2))
        ts.append(fs.count(5))
        for j in children:
            parents[j] = i
        return i
    seen=set(); parents=[]; hs=[]; ts=[]
    try:
        for p in factor((5**e+1)//2):
            visit(p)
    except ValueError:
        return None
    assert evaluate(parents, hs, ts) == (5**e+1)//2
    return parents,hs,ts


def main():
    rng=random.Random(1052)
    counts=[0,0,0]
    fixtures=[]
    for _ in range(6000):
        n=rng.randrange(1,13)
        parents=[rng.choice([None]+list(range(i+1,n))) for i in range(n)]
        hs=[rng.randrange(1,6) for _ in range(n)]
        ts=[rng.randrange(0,9) for _ in range(n)]
        row=check(parents,hs,ts)
        counts=[x+y for x,y in zip(counts,row)]
        fixtures.append([parents,hs,ts])
    actual=[]
    for e in range(1,15):
        f=exact_forest(e)
        if f is None:
            continue
        p,h,t=f
        check(*f)
        W=sum(t); H=sum(h); X=e-W
        actual.append({'e':e,'H':H,'W':W,'X':X,'J':sum(x>0 for x in t),'data':f})
    rows=[]
    for X in range(1,21):
        H=(5**X).bit_length()-1
        c=logfloor(2*3**H+1,5)
        bound=X+c*(2**(H-1)-1)
        rows.append({'X':X,'H5':H,'c':c,'e_upper_general':bound})
    print(json.dumps({'fixtures':fixtures,'counts':counts,'exact_source_forests':actual,'bounds':rows},separators=(',',':')))

if __name__=='__main__': main()
