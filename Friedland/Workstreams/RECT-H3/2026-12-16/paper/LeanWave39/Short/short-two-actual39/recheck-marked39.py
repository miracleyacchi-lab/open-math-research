"""Independent literal parser for the ordinary route tree; no numerical
linear algebra, no credit for Lean compilation or for the marked joins."""
from pathlib import Path
import re,hashlib,json,sys,statistics
assert __debug__
src=Path('PairRoutes39.lean').read_text()
known={};seen=[];uses=[];stats={'arms':0,'two':0,'owner':0,'small':0,'ab':0,'bc':0,'split':0}
def parse(s):
 ts=iter(re.findall(r'[()]|[^()\s]+',s))
 def read():
  n=next(ts)
  if n=='(':
   k=next(ts)
   if k=='Route.small':
    assert next(ts)=='inverse_check'
    t=(2,2,3,0,3,3,0);stats['small']+=1
   elif k=='Route.ab':
    a,b,c,r,x,y,z=read();t=b,a,c,r,y,x,z;stats['ab']+=1
   elif k=='Route.bc':
    a,b,c,r,x,y,z=read();t=a,c,b,r,x,z,y;stats['bc']+=1
   elif k=='Route.split':
    a,b,c,d,r,s,x,p,y,q,z=(int(next(ts))for _ in range(11))
    assert min(a,b,c,d)>0 and min(r,s,x,p,y,q,z)>=0
    assert read()==(a,b,c,r,x,y,z+s)
    assert read()==(a,b,d,s,p,q,z+r)
    t=(a,b,c+d,r+s,x+p,y+q,z);stats['split']+=1
   else:raise ValueError(k)
   assert next(ts)==')';return t
  elif n=='Route.arm':stats['arms']+=1;return 1,1,1,0,0,0,1
  elif n=='Route.two':stats['two']+=1;return 1,1,1,0,0,1,1
  elif n=='Route.owner':stats['owner']+=1;return 1,1,1,1,0,0,0
  uses.append(n);return known[n]
 result=read();assert list(ts)==[]
 return result
def slack(a,b,c,r,x,y,z):
 return (a+b+c-2)*r+a*x+b*y+c*z-a*b*c
pat=r'^(?:private )?theorem (\w+) : Route ([0-9 ]+) :=\s*([^\n]+)'
for name,indices,prf in re.findall(pat,src,re.M):
 assert name not in known
 got=parse(prf);needed=tuple(map(int,indices.split()))
 assert got==needed and slack(*got)>=0,(name,got,needed)
 known[name]=got
assert len(known)==len(re.findall('theorem ',src))==1152
assert set(known)-set(uses)=={f'route{b}_{n}'for b in [120,139]for n in range(8)}
cases=[]
for b,c,r,k,u in [(120,124,703,3,17),(139,141,811,4,23)]:
 R=r-u;l=c-k;a=12
 assert r*(a+b+c-2)==a*b*c+2
 ks=[known[f'route{b}_{n}']for n in range(8)]
 assert ks[0]==(a,1,k,0,0,u+1,6)
 assert ks[1]==(a,b-1,k,u,0,0,R-6)
 assert sum(slack(*t)for t in ks)==1
 assert slack(a,b,k,u,0,0,R)==-1
 assert slack(a,b,l,R,0,0,u)==3
 branches=[]
 for offset in [2,5]:
  L,A,C=ks[offset:offset+3];p,j=L[1:3];e=L[4]+1;g=L[5]
  h=C[3]+e;z=C[-1]-e;f=A[5]+g
  assert min(e,g)>0 and 0<j<l and f<=R-h and 0<=z<=u
  assert L==(1,p,j,0,e-1,g,0)
  assert A==(a-1,p,j,e,0,f-g,z+h-e)
  assert C==(a,p,l-j,h-e,0,R-h-f,z+e)
  assert slack(a,p,l,h,0,R-h,z)==1+sum(slack(*t)for t in [L,A,C])
  branches.append((p,h,z,j,e,f,g))
 assert [sum(t)for t in zip(*[v[:3]for v in branches])]==[b,R,u]
 cases.append(dict(a=a,b=b,c=c,r=r,k=k,u=u,R=R,n=6,branches=branches,leaves=ks))
# For every split expression, alter the first requested axis dimension.
# The old children must now be rejected by the independent parser.
original=stats.copy();negative=0
for name,indices,prf in re.findall(pat,src,re.M):
 if 'Route.split 'not in prf:continue
 bad=re.sub(r'Route\.split (\d+)',lambda m:'Route.split '+str(int(m[1])+1),prf,count=1)
 assert bad!=prf
 try:parse(bad)
 except AssertionError:negative+=1
 else:raise ValueError(('bad split accepted',name))
assert negative==original['split']
out=dict(source_sha256=hashlib.sha256(src.encode()).hexdigest(),local_cells=len(known)-16,rejected_changed_splits=negative,constructors=original,targets=cases,
  scope='Independent exact parsing of the 16 ordinary route trees and branch arithmetic only. Not a proof of the gluing lemma or of a GridSpan.')
print(json.dumps(out,indent=2,sort_keys=True))
