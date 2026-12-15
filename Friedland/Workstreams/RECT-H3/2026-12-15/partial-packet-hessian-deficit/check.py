from math import isqrt
from collections import Counter

def ceil(x,y): return (x+y-1)//y

def test(a,b,c,exhaustive=False):
 L=a+b-2;r=ceil(a*b*c,L+c);E=a*b-r;g,Y=divmod(E,L);K=r-g*c;S=K*L-c*Y
 k=next((k for k in range(1,a) if k*(L-k)>=r),a)
 if k==a:return None
 if Y<L-g*(g+1): old=0
 elif g==1:
  q=min(Y//2,((a-1)//2)*((b-1)//2));old=min(K,c*q//(q+1))
 else:
  q=min(Y//(g*(g+1)),(b-2*g)//(g+1));old=min(K,max(min(c-2,c*q//(q+1)),c//2 if Y>=L-2*g else 0))
 oldbound=(K-old)*(L-k)-S
 A=a-g;B=b-g;u=g+1; C=g*(g+1)
 if g==1:q=(A//u)*(B//u);minsmall=1
 else:q=max((A//u)*((B-g)//u),((A-g)//u)*(B//u),(A//u)*(B//u)-1);minsmall=2
 smax=min(K,c-minsmall,c*q//(q+1))
 best=oldbound;best_s=old;best_tag='old';best_eta=0
 w=Y//C
 cand={0,smax}
 for j in (w,w+1):
  v=c*j//(j+1);cand.update((max(0,min(smax,v)),max(0,min(smax,v+1))))
 for s in (range(smax+1) if exhaustive else sorted(cand)):
  n=c-s;d,j=divmod(s,n)
  extra=(n-j)*min(Y,d*C)+j*min(Y,(d+1)*C)
  eta=s*max(L-Y,C)-extra
  assert eta>=0
  val=eta+(K-s)*(L-k)-S
  if val<best:best=val;best_s=s;best_tag='partial';best_eta=eta
 for s in (range(min(K,c//2)+1) if exhaustive else sorted({0,min(K,c//2)})):
  cap=max(0,Y-L+C); base_big=min(E,(g+1)*L-C)
  base=(c-s)*(g*L-g*(g-1))+s*base_big
  recovered=(c-2*s)*g*(g-1)+s*min(g*(g-1)+Y,C)+s*min(cap,g*(g-1))
  eta=(g*c+s)*L-base-recovered
  assert eta>=0
  val=eta+(K-s)*(L-k)-S
  if val<best:best=val;best_s=s;best_tag='alternating';best_eta=eta
 return oldbound,best,g,Y,best_s,best_tag,r,E,S,k,best_eta

if __name__=='__main__':
 C=Counter(); by=Counter(); ex=[]; nontrivial=[]
 for a in range(4,26):
  for b in range(a,51):
   for c in range(b+1,(a-1)*(b-1)):
    C['shapes']+=1;t=test(a,b,c)
    if t is None:continue
    assert t[:2]==test(a,b,c,True)[:2]
    C['breakpoint matches exhaustive']+=1
    old,new,g,Y,s,tag,r,E,S,k,eta=t
    if new<old:C['improved']+=1
    if old>0>=new:
     C['additional']+=1;by[g]+=1;C[tag]+=1
     if S==0:C['perfect']+=1
     L=a+b-2
     if (g*c+s)*L-eta<c*E:C['needs Hessian for this selected rank bound']+=1
     if not ((a in (4,5) and c==b+1) or (a==4 and b%2==0 and c==b+2) or (a==6 and b%2==0 and c==b+4)):C['in official open child']+=1
     if Y< a+b-2-g*(g+1):C['below threshold']+=1
     if len(ex)<12:ex.append((a,b,c,t))
     if g>=2 and len(nontrivial)<12:nontrivial.append((a,b,c,t))
 print(C); print('g:',by);print('examples:',ex);print('g>=2 examples:',nontrivial)

# Observed local run:
# Counter({'shapes': 295020, 'breakpoint matches exhaustive': 288921, 'improved': 192294, 'additional': 2017, 'partial': 2017, 'in official open child': 1993, 'below threshold': 698, 'needs Hessian for this selected rank bound': 434})
# g: Counter({1: 1057, 2: 664, 3: 214, 4: 57, 5: 25})
