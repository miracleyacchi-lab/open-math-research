"""Arithmetic census of the seven released endpoint packets (not a Lean proof).
Run in the last packet: python3 scope28.py ../first ../second ../third ../fourth ../fifth ../sixth .
or replace the seven arguments by the actual packet directories.
"""
from pathlib import Path as P
import collections,hashlib,sys,gzip,re
def keys():
 for a in range(13,25):
  for b in range(a,35):
   l=a+b-2
   for c in range(2*l-5,(a-1)*(b-1)):
    e=a*b*l//(l+c)
    if e<=3*b:break
    r=a*b-e
    yield a,b,c,r,e,r*l-e*c,min((a-1)*(b-1)-1,r*l//e)
def easy(a,b,c,r):
 return (b*c<=r+(r//a)*(b+c-2) or a*c<=r+(r//b)*(a+c-2) or
         a*b<=r+min(a//2,b//2,r//c)*(a+b-2))
def tables(root):
 out=[]
 for l in (root/'SOURCE_SHA256').read_text().splitlines():
  sha,fn=l.split()
  if fn=='NarrowFinal28.lean':
   p=root/fn
   assert hashlib.sha256(p.read_bytes()).hexdigest()==sha
   hits=re.findall(r'theorem grid[0-9]+ : GridSpan (\d+) (\d+) (\d+) (\d+) :=',p.read_text())
   assert len(hits)==3
   for v in hits:
    a,b,c,r=map(int,v)
    assert (a*b*c+a+b+c-3)//(a+b+c-2)==r
    out.append((a,b,c))
   continue
  if not re.fullmatch('Narrow27[A-Z][0-9]+.lean',fn):continue
  p=root/fn
  src=p.read_bytes() if p.exists() else gzip.decompress(b''.join(f.read_bytes()for f in sorted(root.glob(fn+'.gz.*'))))
  assert hashlib.sha256(src).hexdigest()==sha
  zs=list(map(int,re.search(rb'Keys : List Nat := \[([^\]]*)',src).group(1).split(b',')))
  out += [(z%32,z//32%128,z//4096)for z in zs]
 return out
d=collections.Counter((a,b,C) for a,b,c,r,e,s,C in keys())
t={ (a,b,C) for a,b,c,r,e,s,C in keys() if c==C and easy(a,b,c,r)}
solved=set()
for j,x in enumerate(sys.argv[1:]):
 rows=tables(P(x))
 u=set(rows)
 assert not u-solved-d.keys() and not (solved&u) and not u&t
 assert {tuple(map(int,l.split()[:3]))for l in (P(x)/'CENSUS.tsv').read_text().splitlines()[1:]}==u
 print('packet',j+1,'unique',len(u),'internal_repeats',len(rows)-len(u),'triple_count',sum(d[k]for k in u))
 solved|=u
print('route_set',len(solved),sum(d[k]for k in solved))
print('analytic_tops',len(t),sum(d[k]for k in t))
print('combined',len(t|solved),sum(d[k]for k in t|solved))
left=d.keys()-solved-t
print('remaining_plateau_reduction',len(left),sum(d[k]for k in left))
print('pointwise_easy_including_nontop',sum(easy(a,b,c,r)for a,b,c,r,*_ in keys()))
print('a13_to_18_triples',sum(a<=18 for a,*_ in keys()))
assert len(solved|t)==15783 and sum(d.values())==25726 and not left
