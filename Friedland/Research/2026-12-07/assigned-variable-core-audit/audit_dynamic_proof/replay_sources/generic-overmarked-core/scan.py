from math import gcd,lcm

def parms(s,m):
 d=s-1;r=(s*m*m+m+d-1)//(m+d);h=m-r//s;k=r%s;W=m-h;e=d-h;Q=h*h-k;A=Q-e*W
 return r,h,k,W,e,Q,A

def cap(s,m,B):
 r,h,k,W,e,Q,A=parms(s,m);d=s-1
 if not (h<k<=Q+k and k<s and A>0 and 2*e+2<=d):return None
 q=W//(2*B);F=W-2*B*q
 if F==1:q-=1;F+=2*B
 if q<1:return None
 L=min(h,k,(d-2*e)//2);H=min(Q-e*F,2*(h-1))
 if H<0:return None
 # one mark to each of k pairs. Allocate head tokens with largest marginal gain first.
 rem=[max(0,2*A-(H if i<k else 0)) for i in range(s)]
 T=[0]*s;budget=q*k
 # First distribute full-gain tokens (each 4B); then partial tokens.
 for i in range(s):
  n=min(q*L,rem[i]//(4*B),budget);T[i]+=n;rem[i]-=4*B*n;budget-=n
 for i in sorted(range(s),key=lambda i:rem[i],reverse=True):
  if budget and T[i]<q*L and rem[i]>0:
   # all remaining partial gains unless budget exhausted in first loop
   assert rem[i]<4*B
   T[i]+=1;rem[i]=0;budget-=1
 assert sum(T)<=q*k and max(T)<=q*L
 return sum(rem),q,F,T,H

def main():
 total=eligible=direct=rounded=perfect=perfectclosed=0;examples=[];fails=[]
 for s in range(5,121):
  # k>h implies h<d, so m+d <= s*d*d/s=d*d (old K>=s)
  for m in range(2*s,(s-1)**2+1):
   r,h,k,W,e,Q,A=parms(s,m)
   if k<=h:continue
   total+=1
   if A<=0 or k>h*h:continue
   opts=[(x[0],B,x) for B in range(2,min(12,W//2)+1) if (x:=cap(s,m,B)) is not None]
   if not opts:continue
   eligible+=1;best,B,x=min(opts);G=lcm(gcd(r,2*s),gcd(r,m));isperfect=r*(m+s-1)==s*m*m
   perfect+=isperfect
   if best==0:direct+=1
   elif best<G:rounded+=1
   if best<G:
    perfectclosed+=isperfect
    if (len(examples)<12 or isperfect and not any(v[-1] for v in examples)):
     examples.append((s,m,h,k,A,B,best,G,isperfect))
   elif len(fails)<5:fails.append((s,m,h,k,A,best,G))
 print('k>h total',total,'eligible',eligible,'direct',direct,'rounded',rounded,'perfect',perfect,'perfect_closed',perfectclosed)
 print('examples',examples);print('fail examples',fails)
if __name__=='__main__':main()
