from collections import Counter
from random import Random
INF=10**12
def costs(a,b,c,r):
 L=a+b-2;E=a*b-r
 if E<=0: return 0,0,0,0,0
 lo,hi=1,a
 while lo<hi:
  m=(lo+hi)//2
  if m*(L+1-m)>=E:hi=m
  else:lo=m+1
 n1=lo if lo*(L+1-lo)>=E else INF
 n2=max(2,(2*E+L-1)//L);n3=max(3,(3*E+L-1)//L)
 return E,L,n1,n2 if n2<=a else INF,n3 if n3<=a else INF
def cost(a,b,c,r):
 E,L,n1,n2,n3=costs(a,b,c,r)
 if E<=0:return 0
 def two(d):return min(d*n1,(d//2)*n2+(d%2)*n1)
 Q=c//3
 old=min(q*n3+two(c-3*q) for q in {0,1,Q,Q-1} if 0<=q<=Q)
 k,e=divmod(E,L)
 if k<1 or e==0:return old
 D=min((a-1)//k,L//e,c);D-=D%2
 if D<4:return old
 g=(c+D-1)//D if c%2==0 else 1+(c-3+D-1)//D
 return min(old,k*c+g)
def dp(a,b,c,r):
 E,L,n1,n2,n3=costs(a,b,c,r)
 if E<=0:return 0
 opts={1:n1,2:n2,3:n3}
 for d in range(4,min(a,c+1),2):
  n=(d*E+L-1)//L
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
    r=(a*b*c+a+b+c-3)//(a+b+c-2)
    v=cost(a,b,c,r);w=cost(a,c,b,r);u=cost(b,c,a,r)
    C['total']+=1;C['third']+=v<=r;C['any_axis']+=min(v,w,u)<=r
    if v>r>=min(w,u):
     C['additional']+=1;C['additional_a_ge_5']+=a>=5;C['first']+=u<=r;C['second']+=w<=r
     if len(examples)<15:examples.append((a,b,c,r,v,w,u))
    if rng.randrange(1000)==0:
     for x,y,z,t in [(a,b,c,v),(a,c,b,w),(b,c,a,u)]:
      assert (dp(x,y,z,r)<=r)==(t<=r),(x,y,z,r,t,dp(x,y,z,r))
      checks+=1
 print(dict(C));print('examples (a,b,c,r,third,second,first):',examples);print('DP comparisons:',checks)
