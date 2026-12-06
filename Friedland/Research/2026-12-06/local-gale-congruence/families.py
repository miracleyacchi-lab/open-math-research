import sys
from pathlib import Path
prev=Path(__file__).resolve().parent.parent/'indicator-cauchy-gale'
if not prev.exists():prev=Path(__file__).resolve().parent.parent/'friedland_indicator_gale'
sys.path.insert(0,str(prev))
from explore import local as prev_local,old
# import current functions via explicit name
import importlib.util
spec=importlib.util.spec_from_file_location('envelope',Path(__file__).with_name('explore.py'));envelope=importlib.util.module_from_spec(spec);spec.loader.exec_module(envelope)
from math import gcd,lcm
from collections import Counter
C=Counter();ex=[]
for u in range(5,31):
 for v in range(u,251):
  S=u+v-2
  for d in range(2,v-1):
   D=S+d;r=u*v-D
   if r*d%D:continue
   t=r*d//D;n=r-t
   if not v<=n<=(u-1)*(v-1):continue
   g=gcd(d,D);L,K=D//g,d//g
   if not u<L<=v or K==1:continue
   c=min(u-3,v-d-1);f=d+c+1
   if f==v or c*(D//d)>=D%d:continue
   B=old(u,v,d,r,t);G=lcm(gcd(r,u),gcd(r,v),gcd(r,n))
   if B<G:continue
   cap=L*d-prev_local(u,v,d,L,K)
   if cap==0:continue
   C['eligible_positive']+=1
   rr=envelope.round_local(u,v,d,L,K,cap)
   if rr<cap:C['improved']+=1
   if rr==0:C['local_full']+=1
   if rr*r//L<G<=cap*r//L:
    C['new_full']+=1
    if len(ex)<40:ex.append((u,v,n,r,d,L,K,cap,rr,G,gcd(L,r,u),gcd(L,r,v)))
print(C);print(*ex,sep='\n')
