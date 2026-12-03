"""Repository adaptation of the executed scan. Reuses prior screen code.
Original executed modules and exact logs are in the conversation archive."""
from math import gcd,lcm
from functools import lru_cache
from collections import Counter
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'partial-arm-degree'))
from scan import U,L,arms,degrees,budget_lines,divceil
def Q(a,b,r,m,t=0):
 return max(0,max(0,a-m)*max(0,b-m)-r+m-t)
def same(a,b,c,r,t):
 m,k=divmod(r,a)
 return (a-k)*Q(b,c,r,m,t)+k*Q(b,c,r,m+1,t)
def transverse(a,b,c,r,t):
 m,k=divmod(r,b);base=0;gains=[]
 for n,q in [(b-k,m),(k,m+1)]:
  if not n:continue
  D=Q(a,c,r,q);base+=n*D;w=max(0,a-q)
  if not w:continue
  f,e=divmod(D,w)
  if f:gains.append((w,n*f))
  if e:gains.append((e,n))
 for w,cnt in sorted(gains,reverse=True):
  v=min(t,cnt);base-=w*v;t-=v
 return base
@lru_cache(maxsize=100000)
def child(a,b,c,r,t):
 if b>c:return child(a,c,b,r,t)
 B=min(same(a,b,c,r,t),transverse(a,b,c,r,t),transverse(a,c,b,r,t))
 M=lcm(gcd(a,r),gcd(b,r,t),gcd(c,r,t))
 return B//M*M
def shared_bound(a,b,c,r,t):
 if t==a:return child(a,b-1,c-1,r-1,0)
 m=r-1;f=m*t//a;g=m*t*(b-1)*(c-1)//(t*(b-1)*(c-1)+(a-t)*b*c)
 return min(child(t,b-1,c-1,k,m-k)+child(a-t,b,c,m-k,k+1) for k in sorted(set(range(max(0,f-3),min(m,f+3)+1))|set(range(max(0,g-3),min(m,g+3)+1))))
def lower_lines(ds,r,all_t=False):
 out=[]
 for i,a in enumerate(ds):
  b,c=[ds[j] for j in range(3) if j!=i]
  ts=range(2,a+1) if all_t else sorted({2,a})
  out.append([(t-1,shared_bound(a,b,c,r,t)) for t in ts])
 return out
def test(ds,r,V,H,lines,lower=None):
 q=arms(ds,r)
 if q is None:return 0
 N=ds[0]*ds[1]*ds[2];d=sum(ds)-2;mod=L(ds,r)
 for x in range(H//mod*mod,0,-mod):
  p=min(d,V-x)
  if p<=0:continue
  z=degrees(ds,r,x)
  if z is None:continue
  cap=[min(d-n,p-h,(N-x)//r-n) for n,h in zip(ds,q)]
  if lower is not None:
   for i,n in enumerate(ds):
    low=max(1,*[divceil(x-W,t) for t,W in lower[i]])
    step=n//gcd(n,r)
    if low>z[i]:z[i]+=divceil(low-z[i],step)*step
  if not all(u<=v for u,v in zip(z,cap)) or sum(z)>2*p:continue
  if all(all(k*t+x<=W for k,W in row) for t,row in zip(z,lines)):return x
 return 0
def main():
 C=Counter();D=Counter()
 for a in range(3,10):
  for b in range(a,17):
   for c in range(b,min(45,(a-1)*(b-1))+1):
    if a==3 and b==c and b%2:continue
    ds=(a,b,c);N=a*b*c;d=sum(ds)-2;r=divceil(N,d)
    if r-1<c:continue
    H=U(ds,r);V=U(ds,r-1)//L(ds,r-1)*L(ds,r-1);ll=budget_lines(ds,r)
    old=test(ds,r,V,H,ll);C['formats']+=1;D['formats']+=1
    if not old:continue
    lo=lower_lines(ds,r);mid=test(ds,r,V,old,ll,lo);B=N-(r-1)*d
    oo=test(ds,r,B,min(H,B-1),ll);om=test(ds,r,B,oo,ll,lo)
    C['improved']+=mid<old;C['new_zero']+=mid==0;C['coprime_improved']+=mid<old and L(ds,r)==1;C['coprime_zero']+=mid==0 and L(ds,r)==1
    C['conditional_improved']+=om<oo;C['conditional_zero']+=oo>0 and om==0;C['conditional_coprime_zero']+=oo>0 and om==0 and L(ds,r)==1
    if not mid and not om:continue
    lo2=lower_lines(ds,r,True);new=test(ds,r,V,mid,ll,lo2);nm=test(ds,r,B,om,ll,lo2)
    D['additional_improved']+=new<mid;D['additional_zero']+=mid>0 and new==0;D['coprime_improved']+=new<mid and L(ds,r)==1
    D['conditional_improved']+=nm<om;D['conditional_zero']+=om>0 and nm==0
 print('ENDPOINT',dict(C));print('ALL_DIRECTIONS',dict(D))
if __name__=='__main__':main()
