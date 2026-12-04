"""Integer verification for path carries and signed cumulative-cut encodings."""
from collections import Counter
from functools import cache
from math import comb, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'joint-budgets-20261204'))
from verify_joint_grid import data, factors, test_certificates


def product_check(x):
    result = factors[x]
    assert prod(p**v for p, v in result.items()) == x
    return result


def ordinary_factors(x):
    return sorted(p for p, v in x.items() if p not in (2, 5) for _ in range(v))


def branches(b, t):
    f = product_check(b**t + 1)
    return [(p, (b**t + 1) // p) for p in ordinary_factors(f)]


def path_check(b, t):
    cnt = 0
    for p, c in branches(b,t):
        p0 = p
        A = 1
        B = H = W = 0
        while True:
            f = product_check(p+1)
            children = ordinary_factors(f)
            if len(children) != 1:
                break
            h,w = f[2],f.get(5,0)
            B += A
            A *= 2**h * 5**w
            W += w
            assert p0 == A*children[0]-B
            assert (b**t+1 + c*B) % 5**W == 0
            if b == 5:
                assert W <= t and 5**w <= 2*c*2**H+1
            H += h
            cnt += 1
            p = children[0]
    return cnt


def checked_binary(a, s):
    source = product_check(2**a+1)
    b0 = source.get(5,0)
    if b0 >= s:
        assert (2**a+1) % 5**s == 0
        return ('cut',), (0,0,0)
    labels = Counter()

    def visit(p, cumulative, last_record):
        labels[p] += 1
        f = product_check(p+1)
        w,h = f.get(5,0),f[2]
        children = ordinary_factors(f)
        mass = cumulative+w
        if mass >= s:
            return None,1,0,0,0
        rows = [visit(q,mass,max(w,last_record)) for q in children]
        negative = sum(row[0] is None for row in rows) % 2
        code = (h,w,negative,tuple(row[0] for row in rows if row[0] is not None))
        return (code, max(1,sum(r[1] for r in rows)),
                h+sum(r[2] for r in rows),w+sum(r[3] for r in rows),
                1+sum(r[4] for r in rows))

    def value(node):
        h,w,minus,children=node
        return (-1)**minus*2**h*5**w*prod(map(value,children))-1

    rows = [visit(p,b0,b0) for p in ordinary_factors(source)]
    code = (b0,sum(r[0] is None for r in rows)%2,tuple(r[0] for r in rows if r[0] is not None))
    v = (-1)**code[1]*5**b0*prod(map(value,code[2]))
    assert (v - 2**a - 1) % 5**s == 0
    L = max(1,sum(r[1] for r in rows))
    h = sum(r[2] for r in rows)
    totalw = b0+sum(r[3] for r in rows)
    assert totalw <= L*(s-1) and sum(r[4] for r in rows) <= h
    return code, (L,h,totalw)


def check_records(a):
    source = product_check(2**a+1)
    b0 = source.get(5,0)
    records = {b0} if b0 else set()
    paths = []

    def visit(p, old):
        f = product_check(p+1)
        w = f.get(5,0)
        if w > max(old):
            records.add(w)
        path = old+(w,)
        paths.append(path)
        for q in ordinary_factors(f):
            visit(q,path)
    for p in ordinary_factors(source):
        visit(p,(b0,))
    old = 0
    for m in sorted(records):
        for path in paths:
            if max(path) < m:
                assert path[-1] <= old
        old = m
    return len(records)


def kernel():
    test_certificates()
    known = {
        6:{2:1,3:1}, 60:{2:2,3:1,5:1}, 90:{2:1,3:2,5:1},
        87360:{2:6,3:1,5:1,7:1,13:1},
        146361946186458562560000:{2:18,3:1,5:4,7:1,11:1,13:1,
                                  19:1,37:1,79:1,109:1,157:1,313:1}}
    for n,f in known.items():
        assert prod(p**t for p,t in f.items()) == n
        assert prod(p**t+1 for p,t in f.items()) == 2*n
        checks = path_check(2,f[2])
        if 5 in f: checks +=path_check(5,f[5])
        print('known',n,'a',f[2],'applicable unary steps',checks)
    binary = list(map(int,data['binary']))
    thresholds = range(1,13)
    total_comparisons=0
    for s in thresholds:
        period=4*5**(s-1)
        encoded={}
        for a in binary:
            key,stats = checked_binary(a,s)
            for b in encoded.get(key,[]):
                assert (a-b)%period==0
                total_comparisons+=1
            encoded.setdefault(key,[]).append(a)
    roots = sum(path_check(2,a) for a in binary)
    fives = sorted(int(e) for e in data['five']) if 'five' in data else [4,43,46]
    roots += sum(path_check(5,e) for e in fives)
    dists=Counter(check_records(a) for a in binary)
    print('binary indices', len(binary), 'thresholds',len(thresholds),
          'signed cuts',len(binary)*len(thresholds),'equal code comparisons',total_comparisons)
    print('source-root unary steps',roots,'five indices',len(fives),'record count distribution',sorted(dists.items()))
    for a in (978,1122):
        print('a',a,'level-6 visible frontier (leaves,dyadic,quinary) in unfolded source',checked_binary(a,6)[1])
    for h in range(20):
        for L in range(1,6):
            for s in thresholds:
                exact = 1+sum(4**n*2**(n+1)*comb(h,n)*comb(L*(s-1)+n+1,n+1) for n in range(h+1))
                assert exact <= 1+2*9**h*comb(L*(s-1)+h+1,h+1)


if __name__ == '__main__':
    kernel()
