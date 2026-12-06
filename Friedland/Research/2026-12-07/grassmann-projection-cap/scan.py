from math import gcd,lcm
from collections import Counter

def ceil(a,b): return (a+b-1)//b

def bounds(a,b,d,c):
 S=a+b-2; D=S+d; r=a*b-D; L,e=divmod(D,d); u=min(a-3,b-d-1)
 if not e: return
 q,h=divmod(d-e,e); k=r-c; f=r-k*L
 if f<=0 or L*u<e or L+1+q*L>b or not h: return
 w=k-f*(q+1); v=min(w,(b-L-1)//L-q)
 if v<=0:return
 assert w*e>=f*h
 B=[min(u*i+t*min(L,(D-(d+u)*i)//d) for i in range(min(L,(D-1)//(d+u))+1)) for t in range(1,h+1)]
 old=f*max(0,h-v*max(0,B[0]-e+1))
 # Necessary conditions monotone in delta, so binary search for the largest possible delta.
 def possible(delta):
  s=ceil(delta,f); p=ceil(w*e-f*h+delta,w)
  return all(t*(h-s)>=v*max(0,B[t-1]-e+p) for t in range(1,s+1))
 lo,hi=0,old+1
 while hi-lo>1:
  mid=(lo+hi)//2
  if possible(mid):lo=mid
  else:hi=mid
 G=lcm(gcd(r,a),gcd(r,b),gcd(r,c))
 return old,lo,G,(L,e,u,q,h,f,w,v,B[0],w*e-f*h)

def run():
 count=Counter(); examples=[]; reductions=[]
 for a in range(5,26):
  for b in range(a,81):
   S=a+b-2
   for d in range(2,b-1):
    D=S+d;r=a*b-D
    if r<=1:continue
    cmax=min((a-1)*(b-1),r*S//D)
    cmin=max(b,(r-1)*S//(D+1)+1)
    for c in range(cmin,cmax+1):
     assert ceil(a*b*c,S+c)==r
     o=bounds(a,b,d,c)
     if o is None:continue
     old,new,G,params=o
     count['tested']+=1
     if new<old:count['improved']+=1
     if old>=G and new<G:
      count['additional_zero_by_G']+=1
      if new==0:count['zero_direct']+=1
      if params[0]<params[1]:count['L_lt_e']+=1
      if len(examples)<30:examples.append((a,b,c,r,d,old,new,G,params))
     if old//G>new//G:count['improved_rounded']+=1
     if old-new>0:reductions.append((old-new,a,b,c,r,d,old,new,G,params))
 print(count)
 for x in examples:print('new_zero',x)
 for x in sorted(reductions,reverse=True)[:10]:print('big_reduction',x)
if __name__=='__main__':run()

def extra():
 cnt=Counter()
 for a in range(5,17):
  for b in range(a,41):
   for d in range(2,b-1):
    S=a+b-2;D=S+d;r=a*b-D
    for c in range(max(b,(r-1)*S//(D+1)+1),min((a-1)*(b-1),r*S//D)+1):
     res=bounds(a,b,d,c)
     if res is None:continue
     old,new,G,(L,e,u,q,h,f,w,v,B0,slack)=res
     if old==0:continue
     lo,hi=0,old+1
     while hi-lo>1:
      mid=(lo+hi)//2
      if h-ceil(mid,f)>=v*max(0,B0-e+ceil(slack+mid,w)):lo=mid
      else:hi=mid
     if new<lo:
      cnt['higher_t_improvement']+=1
      if new<G<=lo:cnt['higher_t_zero']+=1
     if slack==0 and old>=G>new:cnt['perfect_new_zero']+=1
 print('small range',cnt)
 for E in range(5,2005):
  a=E+2;b=E*E-E-2;d=E+1;r=E**3-5*E-3;k=E*E-3;c=r-k
  D=a+b-2+d;L,e=divmod(D,d);f=r-k*L;w=k-f;S=a+b-2
  assert L==E-1 and e==E and f==E*E-2*E-6 and w==2*E+3
  assert 0<=k*D-r*d<S+c and b<=c<=(a-1)*(b-1)
  assert f>0 and f<=(E-1)*w and b>=2*L+1
  assert bounds(a,b,d,c)[:2]==(f,0)
 print('unbounded family instances',2000)
if __name__=='__main__':extra()
