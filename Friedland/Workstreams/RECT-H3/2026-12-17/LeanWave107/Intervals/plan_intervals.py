"""Candidate certificates for the *unproved as a catalog* scalar cover.
Every comparison is exact. A row is tested only at two widths; a Lean
certificate still needs the common affine interpolation and exact cover.
"""
from pathlib import Path
from collections import defaultdict
from itertools import groupby
import hashlib,json,sys
ceil=lambda n,d:-(-n//d)
data=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(data).hexdigest()=="24ab896730b55e2387a0dcbb589bf118856030c15be593d71dd5b97f631efcb6"
roster=[tuple(map(int,l.split()[:2])) for l in data.decode().splitlines()]
by=defaultdict(list)
for a,b in roster:
 p=b%2;m=(b+p)//2
 r=ceil(a*b*(a+b+1),2*a+2*b-1)
 by[a,p,r-a*m].append(m)
runs=[]
for (a,p,h),ms in sorted(by.items()):
 for _,grp in groupby(enumerate(sorted(ms)),lambda im:im[1]-im[0]):
  vals=[m for _,m in grp]
  runs.append((a,p,h,vals[0],vals[-1]))
def setup(a,p,h,m):
 b=2*m-p;r=a*m+h;D=2*a+2*b-1; sig=r*D-a*b*(a+b+1)
 n2=2*h-a*(1-p);n1=a-n2
 if p:N1=n1*m; N2=r-N1
 else:N2=n2*(m+1); N1=r-N2
 X1=(b-m-1)*(a-1)+b+2-r
 X2=(b-m)*a+b+1-r
 return b,r,D,sig,n1,n2,N1,N2,X1,X2
def cert(a,p,h,l,u):
 points=[setup(a,p,h,m) for m in [l,u]]
 _,_,_,_,n1,n2,_,_,_,_=points[0]
 if min(n1,n2)<4:return
 for k in (0,7,6,8,5,4,3,2,1,9,10):
  zl=min(a*(x1-2*k)+s-(a-1) for _,_,_,s,_,_,_,_,x1,_ in points)
  zh=max(a*(x2-2*k)+s+(a-1) for _,_,_,s,_,_,_,_,_,x2 in points)
  if zl<0:continue
  Q=[]
  for m,(b,r,D,s,n1,n2,N1,N2,x1,x2) in zip([l,u],points):
   V=N2-k*a;T=N1+2*V
   if b<m+1 or not 0<=s<D or x1<0 or min(N1,V)<0 or T<=0:break
   if N1*zl<7*a*T or V*zl+k*a*T<10*a*T:break
   if 2*(zh+2*k*a)+5*(a-1)*a>(b-m-1)*(a-1)*a:break
   if (ceil(a,n1)+1)*3>m or (ceil(a,n2)+1)*5>b-m+1:break
   Q.append((ceil(N1*zh+a*T,a*T),ceil(V*zh+k*a*T,a*T)))
  if len(Q)!=2:continue
  U1=max(v[0] for v in Q);U2=max(v[1] for v in Q)
  good=True
  for m,(b,r,D,s,n1,n2,N1,N2,x1,x2) in zip([l,u],points):
   m1=b-m+1;m2=m+1
   if N1<3*(a+n1-1)+max(m1+2*U1,2*m1+U1) or N2<5*(a+n2-1)+max(m2+2*U2,2*m2+U2):
    good=False;break
  if good:return dict(a=a,parity=p,h=h,lo=l,hi=u,k=k,zlo=zl,zhi=zh,U1=U1,U2=U2)
out=[]; misses=[]
for a,p,h,l,u in runs:
 while l<=u:
  first=cert(a,p,h,l,l)
  if first is None:
   misses.append((a,2*l-p));l+=1;continue
  lo=l;hi=u
  while lo<hi:
   k=(lo+hi+1)//2
   if cert(a,p,h,l,k):lo=k
   else:hi=k-1
  out.append(cert(a,p,h,l,lo));l=lo+1
covered={(r["a"],2*m-r["parity"]) for r in out for m in range(r["lo"],r["hi"]+1)}
assert len(covered)==sum(r["hi"]-r["lo"]+1 for r in out)
assert covered.isdisjoint(misses) and covered|set(misses)==set(roster)
json.dump(dict(rows=out,misses=misses),sys.stdout,indent=2)
print(f'\nRANK_PLATEAUX={len(runs)} CERT_ROWS={len(out)} COVERED={len(covered)} MISSES={len(misses)}',file=sys.stderr)
