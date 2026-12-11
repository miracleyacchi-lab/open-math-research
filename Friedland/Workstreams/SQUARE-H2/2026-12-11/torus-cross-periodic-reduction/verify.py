"""Exact audit of the retained TorusAnchor13_258.lean cross matrices.
Usage: python3 verify.py path/to/TorusAnchor13_258.lean
"""
import hashlib
import re
import sys
from pathlib import Path

source = Path(sys.argv[1]).read_bytes()
print('source_git_blob', hashlib.sha1(b'blob '+str(len(source)).encode()+b'\0'+source).hexdigest())
pure = list(map(int, re.findall(r'\d+', re.search(r'pure := #\[([\s\S]*?)\] \}', source.decode()).group(1))))
assert len(pure) == 13*29
P, Q, N = 1009, 1013, 126
M = P*Q
assert M == 1022117

def matrix(p, b, c):
    return [[(pure[29*t+i]*pow(11,36*(b if arm<2 else c)*i,p)*
              (pure[29*t+13+j] if arm<2 and l==arm else
               pure[29*t+21+l] if arm>=2 and j==arm-2 else 0))%p
             for i in range(13) for j in range(2) for l in range(2)]
            for t in range(13) for arm in range(4)]

def det_mod(A, p):
    A = [r[:] for r in A]
    det = 1
    for j in range(len(A)):
        u = next((u for u in range(j,len(A)) if A[u][j]),None)
        if u is None:
            return 0
        if u != j:
            A[u], A[j] = A[j], A[u]
            det = -det
        v = A[j][j]
        det = det*v%p
        for i in range(j+1,len(A)):
            z = A[i][j]*pow(v,-1,p)%p
            if z:
                A[i][j:] = [(x-z*y)%p for x,y in zip(A[i][j:],A[j][j:])]
    return det%p

periods = {P:28,Q:23}
for p,L in periods.items():
    assert pow(11,36*L,p)==1
    assert all(pow(11,36*d,p)!=1 for d in range(1,L))
    for b in range(N):
        for t in range(13):
            for i in range(13):
                actual = pure[29*t+i]*pow(11,36*b*i,M)%M
                assert actual%p == pure[29*t+i]*pow(11,36*b*i,p)%p
            for u in [13,14,21,22]:
                assert pure[29*t+u]%M%p == pure[29*t+u]%p

pairs = {(b,c) for b in range(N) for c in range(N) if b!=c}
classes = {P:set(),Q:set()}
counts = {P:0,Q:0}
for b,c in sorted(pairs):
    d = c-b
    p = P if d%28 else Q
    L = periods[p]
    r = d%L
    assert r!=0 and (b+r)%L==c%L
    classes[p].add(r)
    counts[p]+=1
    for i in range(13):
        assert pow(11,36*b*i,p)*pow(11,36*r*i,p)%p==pow(11,36*c*i,p)
assert classes[P]==set(range(1,28))
assert classes[Q]=={3,5,8,10,13,15,18,20}
for p in [P,Q]:
    dets = {d:det_mod(matrix(p,0,d),p) for d in sorted(classes[p])}
    assert all(dets.values())
    print('prime',p,'classes',len(dets),'covered',counts[p],'determinants',dets)
print('PASS',len(pairs),'ordered pairs; 35 representative determinants')
