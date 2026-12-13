#!/usr/bin/env python3
"""Audit only the affine-score gluing metadata, not the inherited matrix ranks."""
import hashlib
import json
from functools import lru_cache
from pathlib import Path
import sys

ROOT = Path('Friedland/Workstreams/SQUARE-H2/2026-12-13')
SOURCES = [
    ('coordinate-core-torus-unification', '0f4e05ca808cab0a26840831ba07f45af23315e8'),
    ('first-axis-core-packet-unification', '977c5a011d0b616791e8111e83b9aef834512851'),
    ('literal-anchor-core-extension', 'a7cbfc3000679ae472fbd8bc0f05ae2ba39fc4cb'),
]


def blob(raw):
    return hashlib.sha1(f'blob {len(raw)}\0'.encode() + raw).hexdigest()


def read(repo, source):
    name, sha = source
    raw = (repo / ROOT / name / 'audit.json').read_bytes()
    if blob(raw) != sha:
        raise ValueError(f'Unexpected source blob: {name}')
    return json.loads(raw)


def allocate(a, k, n1, n0, d, q):
    # Exactly the ordering and tie break of literal-anchor-core-extension/verify.py.
    @lru_cache(None)
    def dp(i, j, b):
        if i + j == 0:
            return 0, 0, ()
        best = None
        for x in range(i + 1):
            for y in range(j + 1):
                if not x + y or (i and not x):
                    continue
                l = (x*n1 + y*n0 + d-1)//d
                if l > b:
                    continue
                rec = dp(i-x, j-y, b-l)
                if rec is None:
                    continue
                cand = (max(l, rec[0]), l+rec[1], ((x, y, l),)+rec[2])
                if best is None or cand[:2] < best[:2]:
                    best = cand
        return best
    sol = dp(k, a-k, q)
    assert sol is not None
    i, j, result = 0, k, []
    for x, y, l in sol[2]:
        result.append(dict(slices=list(range(i,i+x))+list(range(j,j+y)),
                           templates=l, columns=x*n1+y*n0))
        i += x
        j += y
    return result


def exponents(weights, sizes, packet=False):
    assert sizes and min(sizes)>0 and sum(sizes)==len(weights)
    ends = [0]
    for size in sizes:
        ends.append(ends[-1]+size)
    offsets = [0]
    for e in ends[1:-1]:
        assert weights[e-1]<weights[e]
        offsets.append(offsets[-1]+weights[e-1]+weights[e])
    count = zero = maximum = 0
    for g in range(len(sizes)):
        for j in range(ends[g],ends[g+1]):
            w = weights[j]
            top = 2*g*w-offsets[g]
            for b in range(len(sizes)):
                e = top-(2*b*w-offsets[b])
                assert e>=0 and (e==0)==(g==b)
                if packet:
                    assert e==(g-b)**2
                count += 1
                zero += e==0
                maximum = max(maximum,e)
    return count,zero,maximum


def audit(c, mode, old):
    a,m,h,q,k,d,N = (c[x] for x in ('a','m','h','q','k','d','N'))
    den=a+2*m-2
    assert 2*q+h==m and a*q+k==(a*m*m+den-1)//den
    assert N==a*h*h-k*(a+2*h-2) and d==a*(a-2*h-2)+4*k
    assert d>0 and q*d>=N>0
    weights=[]
    if mode=='coordinate':
        v=c.get('weights',[h*h*i for i in range(a)]+[h*j for j in range(h)]+list(range(h)))
        assert len(v)==a+2*h
        for i in range(a):
            for j in range(h):
                for l in range(h):
                    if (i==j and i<k) or (i==l and i<k) or (j==l and j<k):
                        continue
                    weights.append(v[i]+v[a+j]+v[a+h+l])
        weights.sort()
        assert len(set(weights))==N
        sizes=[min(d,N-j) for j in range(0,N,d)]
        assert len(sizes)==c['groups']
        used=len(sizes)
    else:
        n0=h*h-k
        n1=n0-2*(h-1)
        groups=c['groups'] if old else allocate(a,k,n1,n0,d,q)
        assert sorted(i for g in groups for i in g['slices'])==list(range(a))
        assert all(g['columns']==sum(n1 if i<k else n0 for i in g['slices'])
                   and g['columns']<=g['templates']*d for g in groups)
        assert max(g['templates'] for g in groups)==c['templates']
        sizes=[g['columns'] for g in groups]
        if not old:
            assert len(sizes)==c['groups'] and max(sizes)==c['max_columns']
        used=sum(g['templates'] for g in groups)
        weights=[g for g,size in enumerate(sizes) for _ in range(size)]
    assert len(weights)==N and used<=q
    count,zero,maximum=exponents(weights,sizes,mode=='packet')
    return dict(a=a,m=m,mode=mode,groups=len(sizes),heads=used,columns=N,
                checks=count,zeros=zero,maximum=maximum)


def rank(rows,p=1009):
    A=[[x%p for x in r] for r in rows]
    rr=0
    for j in range(len(A[0])):
        pivot=next((i for i in range(rr,len(A)) if A[i][j]),None)
        if pivot is None:
            continue
        A[rr],A[pivot]=A[pivot],A[rr]
        A[rr]=[x*pow(A[rr][j],-1,p)%p for x in A[rr]]
        for i in range(rr+1,len(A)):
            u=A[i][j]
            A[i]=[(x-u*y)%p for x,y in zip(A[i],A[rr])]
        rr+=1
    return rr


def self_test():
    p=1009
    w=[0,2,5,8,10]; g=[0,0,1,1,2]; C=[0,7,25]
    M=[2*b*x-C[b] for b,x in zip(g,w)]
    # Same base template in all three blocks, only one row in the last block.
    S=[[1]*5,[0,1,2,3,4]]
    rows=[(0,S[0]),(0,S[1]),(1,S[0]),(1,S[1]),(2,S[0])]
    for t in [0,1,2,17,1008]:
        B=[[v*pow(t,M[j]-2*b*w[j]+C[b],p)%p for j,v in enumerate(s)] for b,s in rows]
        if t==0:
            assert rank(B)==5
        else:
            A=[[v*pow(t,-2*b*w[j],p)%p for j,v in enumerate(s)] for b,s in rows]
            assert B==[[v*pow(t,C[b]+M[j],p)%p for j,v in enumerate(r)] for (b,_),r in zip(rows,A)]
    c=dict(a=9,m=28,h=4,q=12,k=4,d=7,N=84,groups=12,weights=[9060315,2627333,6741881,8895486,4738918,3466094,9106499,3937250,5309362,3853082,2425080,188715,5943073,5597341,4926620,4704654,985689])
    assert audit(c,'coordinate',True)['maximum']==200398397
    assert audit(dict(a=11,m=441,h=5,q=218,k=3,d=1,N=218,groups=218),'coordinate',True)['checks']==47524
    c=dict(a=9,m=10,h=4,q=3,k=7,d=19,N=39,templates=1,groups=[dict(slices=[7],templates=1,columns=9),dict(slices=[0,8],templates=1,columns=12),dict(slices=list(range(1,7)),templates=1,columns=18)])
    assert audit(c,'packet',True)['checks']==117
    assert exponents([0,0,1,1,1,2],[2,3,1],True)==(18,6,4)
    print('SELF_TEST_PASSED')


def main():
    if len(sys.argv)==2 and sys.argv[1]=='--self-test':
        self_test();return
    if len(sys.argv)!=2:
        raise SystemExit('usage: audit.py REPO_ROOT | --self-test')
    repo=Path(sys.argv[1]); a,b,c=[read(repo,s) for s in SOURCES]
    assert not c['failed']
    results=[audit(x,'coordinate',True) for x in a['profiles']]+[audit(x,'packet',True) for x in b['profiles']]+[audit(x,x['mode'],False) for x in c['passed']]
    assert len({(x['a'],x['m']) for x in results})==len(results)==107
    summary={k:sum(x[k] for x in results) for k in ('groups','heads','columns','checks','zeros')}
    summary['maximum']=max(x['maximum'] for x in results)
    summary['coordinate']=sum(x['mode']=='coordinate' for x in results)
    summary['packet']=len(results)-summary['coordinate']
    assert summary==dict(groups=1292,heads=2272,columns=30778,checks=357583,zeros=30778,maximum=200398397,coordinate=52,packet=55)
    print(json.dumps(summary,sort_keys=True))


if __name__=='__main__':
    main()
