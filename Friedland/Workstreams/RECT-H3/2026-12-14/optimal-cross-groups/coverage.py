from collections import Counter
from random import Random
INF=10**12

def costs(a,b,c):
 L=a+b-2;r=(a*b*c+L+c-1)//(L+c);E=a*b-r
 lo,hi=1,a
 while lo<hi:
  m=(lo+hi)//2
  if m*(L+1-m)>=E:hi=m
  else:lo=m+1
 n1=lo if lo*(L+1-lo)>=E else INF
 n2=max(2,(2*E+L-1)//L);n3=max(3,(3*E+L-1)//L)
 return r,E,L,n1,n2 if n2<=a else INF,n3 if n3<=a else INF

def oldcost(c,n1,n2,n3):
 def two(d):return min(d*n1,(d//2)*n2+(d%2)*n1)
 Q=c//3
 return min(q*n3+two(c-3*q) for q in {0,1,Q,Q-1} if 0<=q<=Q)

def family(a,c,E,L,old,only_one=False):
 k,rem=divmod(E,L)
 if k<1 or rem==0 or (only_one and k!=1):return old
 D=min((a-1)//k,L//rem);D-=D%2
 if D<4:return old
 g=(c+D-1)//D if c%2==0 else 1+(c-3+D-1)//D
 return min(old,k*c+g)

def dp(a,c,E,L,n1,n2,n3):
 opts={1:n1,2:n2,3:n3}
 for d in range(4,min(a,c+1),2):
  n=((d*E+L-1)//L)
  # local n multiple d, or n = q*d+1; choose smallest such >=n
  q,u=divmod(max(d,n),d)
  if u>1:q+=1;u=0
  n=q*d+u
  if n<=a:opts[d]=n
 f=[0]+[INF]*c
 for j in range(1,c+1):f[j]=min(f[j-d]+v for d,v in opts.items() if d<=j)
 return f[c]

if __name__=='__main__':
 C=Counter();examples=[];rng=Random(20261214);checks=0
 for a in range(4,51):
  for b in range(a,51):
   for c in range(b+1,(a-1)*(b-1)):
    r,E,L,n1,n2,n3=costs(a,b,c);base=oldcost(c,n1,n2,n3)
    old=family(a,c,E,L,base,True);new=family(a,c,E,L,old)
    C['total']+=1;C['prior']+=old<=r;C['new']+=new<=r
    if old>r>=new:
     C['additional']+=1;C['additional_a_ge_5']+=a>=5;C['k='+str(E//L)]+=1
     if len(examples)<12:examples.append((a,b,c,r,old,new,E//L))
    if rng.randrange(500)==0:
     dpval=dp(a,c,E,L,n1,n2,n3)
     assert (dpval<=r)==(new<=r),(a,b,c,r,dpval,new)
     checks+=1
 print(dict(C));print('examples (a,b,c,r,prior,new,k):',examples);print('DP comparisons:',checks)
