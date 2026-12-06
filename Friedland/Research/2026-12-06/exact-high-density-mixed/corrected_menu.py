from math import gcd,lcm
import numpy as np

def dp(u,v,n,r,old):
 S=u+v-2;D=u*v-r;inf=10**8
 A=np.full((n+1,r+1),inf,dtype=np.int64);A[0,0]=0
 for s in range(1,min(n,u)+1):
  for L in range(s,min(r,u)+1):
   if s==1:cost=max(0,D-L*(u+v-L-1))
   elif old and s>=3 and L>=2*s:cost=s*max(0,D-L*S//s)
   else:cost=max(0,s*D-L*S)
   for j in range(s,n+1):np.minimum(A[j,L:],A[j-s,:r+1-L]+cost,out=A[j,L:])
 return int(A[n,r])
if __name__=='__main__':
 ct=improve=added=raw=0;examples=[]
 for u in range(5,13):
  for v in range(u,23):
   for n in range(v,min(35,(u-1)*(v-1))+1):
    r=(u*v*n+n+u+v-3)//(n+u+v-2)
    if r<2*n:continue
    b=dp(u,v,n,r,False);a=dp(u,v,n,r,True)
    assert b<=a
    g=lcm(gcd(r,u),gcd(r,v),gcd(r,n));ct+=1;improve+=b<a;added+=b<g<=a;raw+=b==0
    if b<g<=a:examples.append((u,v,n,r,b,a,g))
 print('fixed sorted split, q>=2',ct,'strict improvements',improve,'new divisor-zero',added,'raw zero',raw)
 print('examples',examples[:20])
