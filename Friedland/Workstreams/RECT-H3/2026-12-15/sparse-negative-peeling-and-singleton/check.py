from fractions import Fraction
from collections import Counter
from math import ceil

def divup(x,y):return -(-x//y)
def params(a,b,c,s):
 L=a+b-2;R=divup(a*b*c,L+c);E=a*b-R;t=s+1
 if not (4<=a<=b<c<(a-1)*(b-1) and s*L<E<t*(L-s)):return
 J=t*L-E;W=s*(s-1);q,rho=divmod(L,J);u=t*c-R
 return L,R,E,t,J,W,q,rho,u

def geom(a,b,s,L,R,E,J,ls,Ps):
 t=s+1;delta=t*(L-s)-E;W=s*(s-1);kap=E-s*(L-s+1)
 lm=max(ls);M=max(Ps);Dmax=max(kap-2*s*l-P for l,P in zip(ls,Ps))
 assert all(kap-2*s*l-P<=l*delta for l,P in zip(ls,Ps))
 # Conservative 3-square and four fixed labels allow any shared unit, only when s>=2.
 p=M+1 if s>=2 else 0;extra=4 if s>=2 else 0;pad=9 if s>=2 else 0
 A=a-s;B=b-s
 # (s+2)/2 upper bound per directed ordinary edge
 sq2=2*lm*t*t+(s+2)*p+2*pad
 sizes=lm*t+p+(3 if s>=2 else 0)
 maxsize=max(t,3) if s>=2 else t
 if not ((maxsize<=A and sizes<=B) or (2*maxsize<=A and sq2<=2*A*B)):return None
 N=R-s-lm*t-p-extra
 if N<max(Dmax+2,delta+1) or R-1<=L:return None
 if lm>=2:
  if N<4*a-6 or a<2*t or 2*t*(L-2*t+1)-E<Dmax+3:return None
  if N-Dmax-lm*(2*(a-t)-1)-(b-2*t)<=0:return None
 return N,Dmax,sq2

def packing(L,R,E,s,J,W,q,rho,u,c,k):
 if not (0<=k<=u and (q-1)*u+k<=c-u):return
 P0=q*W+rho;P1=max(0,(q+1)*W-J+rho);Z=u-k
 P=[P0]*Z+[P1]*k
 if sum(P)>c*W:return
 odd=[i for i,p in enumerate(P) if p%2]
 D=P[:]
 if len(odd)%2:D[odd.pop()]+=1
 B=len(odd)//2
 for i in odd:D[i]-=1
 assert all(p>=0 and p%2==0 for p in D)
 bins=[p//2 for p in D];waste=c*W//2-sum(bins)-B
 if waste<0:return
 bins.append(waste);T=W//2-1;ends=set(odd);places=[]
 if T and B:
  # At least one ordinary short list outside every particular endpoint.
  cap=[d//T for d in bins]
  if sum(cap)<B:return
  ext=next((i for i,d in enumerate(cap) if d and i not in ends),None)
  if ext is not None:
   places.append(ext);bins[ext]-=T
  elif B>=2:
   inds=[i for i,d in enumerate(cap) if d]
   if len(inds)<2:return
   for i in inds[:2]:places.append(i);bins[i]-=T
  else:return
  # First empty exact-multiple ordinary bins whenever possible.
  for i in sorted(range(u),key=lambda j:bins[j]//T):
   if bins[i]>0 and bins[i]%T==0 and bins[i]//T<=B-len(places):
    places += [i]*(bins[i]//T);bins[i]=0
  for i in range(len(bins)):
   n=min(bins[i]//T,B-len(places));places += [i]*n;bins[i]-=n*T
  assert len(places)==B and (any(i not in ends for i in places) or len(set(places))>=2)
 nact=sum(p>0 for p in bins[:-1])
 if s>2 and c-B<nact:return
 # Descending greedy exact check, by maximizing remaining capacity.
 import heapq
 heap=[-p for p in bins];heapq.heapify(heap)
 for z in range(s-1,0,-1):
  for _ in range(c-B):
   m=-heapq.heappop(heap)
   assert m>=z
   heapq.heappush(heap,-(m-z))
 assert not any(heap)
 return ([q-1]*Z+[q]*k,P,B,nact)

def find(a,b,c,s):
 p=params(a,b,c,s)
 if not p:return
 L,R,E,t,J,W,q,rho,u=p
 if u<=0:return
 if s==1:
  l=divup(L-J,J)
  if l*u>c-u:return
  g=geom(a,b,s,L,R,E,J,[l],[0])
  if g:return ('s1',l,g)
  return
 if not rho or c<=L+2*q+2*s+2:return
 for k in sorted(set([divup(u*rho,J),min(u,c-q*u),0])):
  if not 0<=k<=u:continue
  P0=q*W+rho;P1=max(0,(q+1)*W-J+rho)
  ls=([q-1] if u-k else [])+([q] if k else [])
  Ps=([P0] if u-k else [])+([P1] if k else [])
  g=geom(a,b,s,L,R,E,J,ls,Ps)
  if not g:continue
  z=packing(L,R,E,s,J,W,q,rho,u,c,k)
  if z:return ('star',k,z[2],z[3],g)

if __name__=='__main__':
 tests=[(40,40,222,5),(40,40,498,2),(184,184,4696,6),(184,184,4776,6)]
 for z in tests:
  print(z,find(*z))
 for s in [1,2,3,4,5,6,8,10,12,16,20]:
  got=[]
  for a in ([12,20,40] if s==1 else sorted(set([2*s+1,2*s+2,3*s+2,4*s+12, max(40,3*s+2)]))):
   if s>1 and a>=4*s*s+40:continue
   for b in range(max(a, (s*(s+1)+3)-a),max(a,(s*(s+1)+3)-a)+30):
    L=a+b-2;t=s+1
    lo=max(b+1,a*b*L//(t*(L-s))-L-2)
    hi=min((a-1)*(b-1)-1,a*b*L//(s*L+1)-L+2)
    for c in range(lo,hi+1):
     p=params(a,b,c,s)
     if not p:continue
     L,R,E,t,J,W,q,rho,u=p
     if rho==0 and s>1:continue
     if s>1 and ((s<=5 and a>=40) or a>=4*s*s+40):continue
     z=find(a,b,c,s)
     if z:
      got.append((a,b,c,s,J,q,rho,u,R*L-c*E,z))
      break
    if got and got[-1][0]==a:break
  print('examples',s,got,flush=True)

if __name__=='__main__':
 # Exact unbounded-parameter formulas checked at finite controls, not used as proof.
 n1=n2=0
 for d in range(3,26):
  for n in range(2,31):
   a=d+2;b=d*(2*n-1);c=d*d*n;s=1
   L,R,E,t,J,W,q,rho,u=params(a,b,c,s)
   assert (L,R,E,J,q,rho,u)==(2*d*n,d*d*(2*n-1),2*b,2*d,n,0,d*d)
   assert R*L-c*E==0 and c-u==(n-1)*u
   assert geom(a,b,s,L,R,E,J,[n-1],[0])
   n1+=1
 for s in range(12,101):
   a=3*s+2;t=s+1;J=3*s*t;L=3*J+t;b=L+2-a;c=(2*s+1)*(9*s+1)
   L_,R,E,t_,J_,W,q,rho,u=params(a,b,c,s)
   assert (L_,t_,J_,q,rho)==(L,t,J,3,t) and R*L-c*E==0
   assert q*W<J-rho<=(q+1)*W and 3*u<=2*c
   ls=[q-1,q];Ps=[q*W+rho,(q+1)*W-J+rho]
   assert geom(a,b,s,L,R,E,J,ls,Ps)
   n2+=1
 print('family formula/geometry controls:',n1,n2)
 for z in [(5,9,18,1),(6,48,65,2),(8,78,98,3),(11,61,84,4),(13,85,112,5),(15,113,144,6),(20,129,168,8),(25,169,224,10),(30,175,232,12),(46,451,540,20),(40,40,223,5)]:
  a,b,c,s=z; f=find(*z);assert f
  L,R,E,t,J,W,q,rho,u=params(*z)
  print('target',z,'sigma',R*L-c*E,'3u-2c',3*u-2*c,'result',f)
 print('PASS')
