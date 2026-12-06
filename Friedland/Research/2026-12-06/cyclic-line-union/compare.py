"""Arithmetic only. Compare selected prior common-cluster upper bounds (not strongest-all-methods)."""
from math import gcd,lcm
# prior_bounds.py is the archived previous common-cluster implementation
from prior_bounds import caps
from verify import bound
count=improved=zero=applicable=0;sums=[0,0];zeros=[0,0];examples=[]
for a in range(3,19):
 for b in range(a,26):
  for c in range(b,min(60,(a-1)*(b-1))+1):
   if a==3 and b==c and b%2:continue
   r=(a*b*c+a+b+c-3)//(a+b+c-2);count+=1
   ax=[(a,b,c),(b,a,c),(c,a,b)];old=min(caps(n,u,v,r)[1] for n,u,v in ax)
   new=old;ok=False
   for n,u,v in ax:
    q,t=divmod(r,n)
    if q>=2 and t>=2 and min(u,v)>=2*q+1 and u*v-q*(n+u+v-2)-t==1:
     new=min(new,max(0,n-t*bound(n,u,v,q)));ok=True
   applicable+=ok
   g=lcm(gcd(r,a),gcd(r,b),gcd(r,c));old=old//g*g;new=new//g*g
   assert new<=old
   improved+=new<old;zero+=new==0 and old>0
   sums[0]+=old;sums[1]+=new;zeros[0]+=old==0;zeros[1]+=new==0
   if new==0 and old>0:examples.append((a,b,c,r,old))
print('selected old/new',count,'applicable',applicable,'improved',improved,'additional zeros',zero,'sums',sums,'zeros',zeros)
print('examples',examples)
