from dynamic import *
import json,sys
# Set PYTHONPATH to the preceding lane-sharing and reduced-core directories.
from lanes import single
from scan import plan,previous
from routing import route

def scan(end):
 counts=dict(total=0,eligible=0,old=0,direct=0,rounded=0,union=0,extra=0,extra_direct=0,extra_rounded=0,perfect_extra=0,perfect_extra_rounded=0)
 examples=[];perfect=[];max_case=None
 for d in range(4,end+1):
  for m in range(2*d+2,previous(d)):
   counts['total']+=1
   old=(plan(d,m) is not None or route(d,m) is not None or single(d,m) is not None)
   counts['old']+=old
   zs=[(v[0],B,v[1],v[2]) for B in (2,3,4) if (v:=bound(d,m,B)) is not None]
   if not zs:counts['union']+=old;continue
   counts['eligible']+=1;cap,B,T,Z=min(zs);G=divisor(d,m);ok=cap<G
   counts['direct']+=cap==0;counts['rounded']+=ok and cap>0;counts['union']+=old or ok
   if not old and ok:
    counts['extra']+=1;counts['extra_direct']+=cap==0;counts['extra_rounded']+=cap>0
    s,r,h,k,W,e,A=parameters(d,m);pf=r*(m+d)==s*m*m;counts['perfect_extra']+=pf;counts['perfect_extra_rounded']+=pf and cap>0
    item=dict(d=d,m=m,r=r,B=B,cap=cap,G=G,T=T,Z=Z,h=h,k=k,W=W,e=e,A=A,perfect=pf)
    if len(examples)<40:examples.append(item)
    if pf and len(perfect)<40:perfect.append(item)
    if max_case is None or cap>max_case['cap']:max_case=item
  if d%10==0:print('progress',d,counts,flush=True)
 print('COUNTS',counts,flush=True)
 print('EXAMPLES',[(x['d']*2+2,x['m'],x['cap'],x['G'],x['B'],x['k']) for x in examples],flush=True)
 print('PERFECT',[(x['d']*2+2,x['m'],x['cap'],x['G'],x['B'],x['k']) for x in perfect],flush=True)
 print('LARGEST_EXTRA_POSITIVE_CAP',max_case,flush=True)
 with open('examples.json','w') as f:json.dump(dict(examples=examples,perfect=perfect,max_case=max_case),f)
if __name__=='__main__':scan(int(sys.argv[1]) if len(sys.argv)>1 else 40)
