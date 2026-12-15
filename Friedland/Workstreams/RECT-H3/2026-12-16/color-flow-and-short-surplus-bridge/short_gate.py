"""Exact arithmetic extension of G63-Gale SHORT_LINEAR / SEED_581.
This verifies only inequality/seed certificates, no new finite tangent ranks.
"""
import json,sys
from collections import Counter
from functools import lru_cache

@lru_cache(maxsize=200000)
def cap(a,x):
 # Strict integer version of the archived uniform flattening rank bound.
 lo,hi=0,(a-1)//2
 if a*(x-a)-2*a+4<=0:return (0,0,0)
 while lo<hi:
  j=(lo+hi+1)//2
  if 2*j*(x+a-j-1)<a*(x-a)-2*a+4:lo=j
  else:hi=j-1
 K=lo+1
 # m=2p must be <a/4 to retain the strict ordinary-rank gate at later widths.
 lo,hi=0,(a-1)//8
 while lo<hi:
  p=(lo+hi+1)//2;m=2*p
  if 4*(m*(x-m)-1)<a*(x-a+2):lo=p
  else:hi=p-1
 pmin=max(1,K-(a-2)//2);pmax=min(lo,K-1)
 if pmin>pmax:return (0,0,0)
 p=max(pmin,min(pmax,(K-1)//2))
 return ((p+1)*(K-p),K,p)
@lru_cache(maxsize=200000)
def exact_cap(a,x,J):
 lo,hi=0,a//2
 while lo<hi:
  j=(lo+hi+1)//2
  if 2*j*(x+a-j-1)<a*(x-a)-2*a+4+J:lo=j
  else:hi=j-1
 K=lo+1
 lo,hi=0,a//8
 while lo<hi:
  p=(lo+hi+1)//2;m=2*p
  if 4*(m*(x-m)-1)<a*(x-a+2)+J:lo=p
  else:hi=p-1
 K=min(K,(a-2)//2+lo)
 pmin=max(1,K-(a-2)//2);pmax=min(lo,K-1)
 if pmin>pmax:return 0
 p=max(pmin,min(pmax,(K-1)//2))
 return (p+1)*(K-p)
def chart_ok(a,x,J,delta):
 return J<=a-3 or (2*J<=a*delta and J<=exact_cap(a,x,J))
def cutoff(a):
 # Known b<=3a. Use canonical positive/equality until first failure or 17a.
 for b in range(3*a+1,a*a+1):
  L=a+b-2
  s=a*b//(2*L-1)
  if s*(s+1)<L:return b
 return a*a+1

def residue_floor(j,r):
 return j-((j-r)%4)
def canonical_good(a,b,s):
 L=a+b-2;c=b+s;E=a*b*L//(L+c)
 lo,hi=1,a-1
 while lo<hi:
  t=(lo+hi+1)//2
  if t*(L-t+1)<=E:lo=t
  else:hi=t-1
 return E<=lo*L

def track(a,delta,par,bT,count):
 s=a-2-delta;D=a+s-2;P=a*D*delta
 b0=a+par;bM=bT-2;SM=2*bM+D;ST=2*bT+D
 jr=(-a*(2*b0+s-a+2))%4
 jmax=residue_floor((P-1)//ST+4,jr)
 if jmax<=0:return None
 CM=cap(a,2*bM+s)[0]
 if jmax>CM or 2*jmax>a*delta:return [delta,par,'target',jmax,CM,bT]
 j=residue_floor(min(jmax,(P-1)//SM),jr)
 if j<=0:return None
 for b in range(b0,bM+1,2):
  x=2*b+s
  if j>cap(a,x)[0]:continue
  count['seed_evaluations']+=1
  S=2*b+D;N=a*b*(b+s);R=(N+S-1)//S;sig=R*S-N;top=(a*(x-a+2)+j)//4
  assert (a*(x-a+2)+j)%4==0
  if 0<=top<=R and sig<=R-top:return None
 return [delta,par,'seed',j,CM,bT]

def individual_residues(a,delta,par,bT,count):
 s=a-2-delta;D=a+s-2;P=a*D*delta;b0=a+par
 jr=(-a*(2*b0+s-a+2))%4 or 4
 jmax=residue_floor((P-1)//(2*bT+D)+4,jr)
 for J in range(jr,jmax+1,4):
  # First width of this critical residue not already covered by the
  # initial known band. Exact inequality J*(2b+D)>=P.
  b=max(bT,((P+J-1)//J-D+1)//2)
  b+=(b-b0)%2;S=2*b+D
  if (J-4)*S>=P:continue
  count['individual_residues']+=1
  surplus=(J*S-P)//4
  assert (J*S-P)%4==0 and surplus>=0
  if J>a-3 and 2*J>a*delta:return [delta,par,'individual_J',J,b,bT]
  # If the first critical format itself is canonical positive, start full.
  if chart_ok(a,2*b+s,J,delta) and canonical_good(a,b,s):
   count['canonical_plateau_start']+=1;continue
  # Search for an earlier known canonical format, not necessarily within
  # the uninterrupted known band. Stop at the first critical width.
  found=False
  for B in range(b0,b,2):
   x=2*B+s
   if not chart_ok(a,x,J,delta):continue
   if B>3*a and not canonical_good(a,B,s):continue
   count['individual_seed_evaluations']+=1
   S0=2*B+D;N=a*B*(B+s);R=(N+S0-1)//S0;sig=R*S0-N;top=(a*(x-a+2)+J)//4
   assert (a*(x-a+2)+J)%4==0
   # Full plateau start or exact independent deletion.
   if top>=R or (0<=top and max(0,sig-(R-top))<=surplus):
    found=True;count['individual_seed_success']+=1
    if top<R and sig>R-top:count['slack_repair']+=1
    break
  if not found:return [delta,par,'individual_seed',J,b,bT]
 return None

def scan(a):
 B=cutoff(a);cap.cache_clear();exact_cap.cache_clear();count=Counter();bad=[]
 for delta in range(1,a-2):
  s=a-2-delta
  for par in range(2):
   b0=a+par;bT=B+((B-b0)%2);count['tracks']+=1
   failure=track(a,delta,par,bT,count)
   if failure:
    start=bT
    while bT<2*a*a and canonical_good(a,bT,s):
     count['canonical_extra']+=1;bT+=2
    if bT>start:
     count['track_extensions']+=1
     failure=track(a,delta,par,bT,count)
   if failure:
    failure=individual_residues(a,delta,par,bT,count)
   if failure:count['failure']+=1;bad.append(failure)
   else:count['success']+=1
 return dict(a=a,cutoff=B,counts=dict(count),bad=len(bad),sample=bad[:4])
if __name__=='__main__':
 lo=int(sys.argv[1]) if len(sys.argv)>1 else 30;hi=int(sys.argv[2]) if len(sys.argv)>2 else 580
 good=[];bad=[]
 for a in range(lo,hi+1):
  o=scan(a);(bad if o['bad'] else good).append(a);print(json.dumps(o),flush=True)
 print(json.dumps(dict(lo=lo,hi=hi,good=good,bad=bad,all_above=(max(bad)+1 if bad else lo))),flush=True)
