"""Arithmetic readback of the BAND-980 roster on fixed Continuation-1104 Scope+Cap.
The only nontrivial gates on this strip are the global Pencil, Spare and
Matching gates, and the seven explicit CENTERED points. At c+1 we only
need the scope on the *same-rank* plateau, preserving E>2b.
This is a reproducible scope census, not a Lean proof of any GridSpan.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from sys import argv

p=Path(argv[1]).read_bytes()
assert sha256(p).hexdigest()=='39124d88bc71aa5e6093a5f2f211a8b7333ee9ae3e02cf29609919a955ef9578'
rows=[tuple(map(int,row.split())) for row in p.splitlines()]
assert len(rows)==len(set(rows))==980
def L(a,b): return a+b-2
def upper(a,b): return (a-1)*(b-1)
def rank(a,b,c): return -(-a*b*c//(L(a,b)+c))
def pencil(a,b,c,R):
    if not (a<=b and c>=2 and c%2==0): return False
    t=min(a,R//(c//2))
    return t>=3 and 2*a*b<=2*R+t*L(a,b)
def spare(a,b,c,R): return b*c<=R+(R//a)*L(b,c)
def matching(a,b,c,R): return a*b<=R+min(a//2,b//2,R//c)*L(a,b)
centered={(25,26,80),(41,43,138),(41,58,166),(41,77,199),
          (42,55,161),(42,73,193),(42,74,196)}
def hits(a,b,c,R):
    E=a*b-R
    assert 13<=a<=b<=64 and L(a,b)+5<=c<upper(a,b) and 2*b<E<=3*b
    # Third-gap cuts require c=L+3; remaining exact G9/Archive points
    # are either outside b<=64 or a>=13, and ArchiveWing requires c<=L+4.
    # SIX_ONE requires a=6. All Case3a integer cuts require 2E<=3b.
    # D9's fixed rank uses E=60 at b=40, below this strip. A17 wing c=L+3.
    assert not (a==13 and b==40 and c<=391 and R==460)
    assert not (a==13 and b==36 and 353<=c<=360 and R==414)
    axes=((a,b,c),(a,c,b),(b,c,a))
    return (any(pencil(*t,R) for t in axes),
            spare(a,b,c,R) or spare(b,a,c,R),
            any(matching(*t,R) for t in axes),
            (a,b,c) in centered)
def in_scope(a,b,c,R): return not any(hits(a,b,c,R))
def cap(a,b,c,R):
    return c+1>=upper(a,b) or rank(a,b,c+1)!=R

candidates=[]
noncap=[]
direct=[]
covered=[]
pencil_spare_remain=0
removed=Counter()
same_rank_transports=[]
for a,b,c in rows:
    R=rank(a,b,c)
    tests=hits(a,b,c,R)
    if not any(tests[:2]): pencil_spare_remain+=1
    if any(tests):
        covered.append((a,b,c,R))
        removed.update(key for key, hit in zip(('pencil','spare','matching','centered'),tests) if hit)
        continue
    candidates.append((a,b,c,R))
    if cap(a,b,c,R):
        direct.append((a,b,c,R))
        continue
    noncap.append((a,b,c,R))
    d=c+1
    while not cap(a,b,d,R):
        d+=1
    same_rank_transports.append((a,b,c,d,R,int((a,b,d) in rows),int(in_scope(a,b,d,R))))
print('Continuation-1104 arithmetic-only census, no rank replay')
print('gate hit counts (not disjoint):',sorted(removed.items()))
print('roster',len(rows),'Pencil/Spare-only remainder',pencil_spare_remain)
print('pass hit tests (not yet Scope)',len(candidates),'latest Scope and Cap',len(direct),'excluded by inherited Cap full',len(noncap))
print('non-Cap later same-rank endpoints also in original roster',sum(row[5] for row in same_rank_transports))
print('non-Cap later same-rank full caps in latest Scope',sum(row[6] for row in same_rank_transports))
print('pilot (13,13,95) live/cap:',(13,13,95,135) in direct,(13,13,95,135) in direct)
print('new D8 (13,38,375) belongs to this THIRD roster:',(13,38,375) in rows)
out=Path(argv[2])
for name,data in (('hit-test-remainder.tsv',candidates),('latest-scope-and-cap.tsv',direct),('same-rank-transports.tsv',same_rank_transports)):
    (out/name).write_text(''.join('\t'.join(map(str,row))+'\n' for row in data))
