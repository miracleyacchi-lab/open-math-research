from math import ceil

def ceildiv(a,b):return -(-a//b)
def params(s,m):
 d=s-1;r=ceildiv(s*m*m,m+d);h=m-r//s;k=r%s;W=m-h;e=d-h;Q=h*h-k;A=Q-e*W
 return h,k,W,e,Q,A,r

def menu(s,m,B,multi):
 h,k,W,e,Q,A,r=params(s,m);d=s-1
 if not (1<=k<=min(s-1,h*h) and A>0): return False
 L=min(h,k,(d-2*e)//2)
 q=W//(2*B);F=W-2*B*q
 if F==1:q-=1;F+=2*B
 if L<1 or q<1:return False
 U=max(0,Q-e*F)
 T0=ceildiv(2*A,4*B)
 if T0>q*L:return False
 gain=[0]+[T0-ceildiv(max(0,2*A-(min(U,2*h-2) if z==1 else min(2*U,2*z*(h-1)))),4*B) for z in range(1,k+1)]
 need=s*T0-q*k
 if need<=k*gain[1]:return True
 if not multi or need>k*max(gain[1:]):return False
 dp=[0]*(k+1)
 for j in range(1,k+1):dp[j]=max(dp[j-z]+gain[z] for z in range(1,j+1))
 return dp[k]>=need

if __name__=='__main__':
 total=one=multi=perfect=addedperfect=0;examples=[]
 for s in range(5,61):
  for m in range(2*s,(s-1)**2+1):
   h,k,W,e,Q,A,r=params(s,m)
   if not(h<k<=min(s-1,h*h) and A>0):continue
   total+=1;perf=r*(m+s-1)==s*m*m;perfect+=perf
   old=any(menu(s,m,B,False) for B in range(2,13));new=old or any(menu(s,m,B,True) for B in range(2,13))
   one+=old;multi+=new;addedperfect+=perf and new and not old
   if new and not old and len(examples)<15:examples.append((2*s,m,r,h,k,perf))
 print(dict(total=total,one_owner=one,multi_owner=multi,additional=multi-one,perfect=perfect,added_perfect=addedperfect))
 print('first additional examples (a,m,r,h,k,perfect):',examples)
