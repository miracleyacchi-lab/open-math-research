from math import gcd,lcm
from itertools import permutations

def caps(n,u,v,r):
 q,t=divmod(r,n);U,V=u-q,v-q;D=U*V
 assert q>=1 and U>0 and V>0
 d=max(0,D-min(q,U)*min(q,V)-q*(n-2)-t)
 e=max(0,D-(U+V-1+min(q,U-1)*min(q,V-1)+q*(n-2)+t-1)) if t else d
 assert e<=d
 return n*d,(n-t)*d+t*e

def main():
 total=0; zeros=[0]*4;sums=[0]*4;improved=0;new=[];new5=[];roundnew=[];perfect=0;perfectzero=0
 for a in range(3,19):
  for b in range(a,26):
   for c in range(b,min(60,(a-1)*(b-1))+1):
    if a==3 and b==c and b%2:continue
    total+=1;s=a+b+c-2;r=(a*b*c+s-1)//s
    old=caps(c,a,b,r)[0];allc=[caps(n,u,v,r) for n,u,v in [(a,b,c),(b,a,c),(c,a,b)]]
    both=min(x[0] for x in allc);newcap=min(x[1] for x in allc);G=lcm(gcd(r,a),gcd(r,b),gcd(r,c));adj=newcap//G*G
    for i,x in enumerate([old,both,newcap,adj]):sums[i]+=x;zeros[i]+=x==0
    improved+=newcap<old
    if r*s==a*b*c:perfect+=1;perfectzero+=adj==0
    if adj==0 and old>0:
     row=(a,b,c,r,old,both,newcap,G);new.append(row)
     if a>=5:new5.append(row)
     if newcap:roundnew.append(row)
 print('TOTAL',total,'zero caps',zeros,'sums',sums,'onehot improved',improved,'perfect',perfect,'perfect zero',perfectzero)
 print('additional',len(new),'additional a>=5',len(new5),'rounding-only',len(roundnew))
 for x in roundnew:print('rounding-only',x)
 print('a>=5 examples',new5[:15])
if __name__=='__main__':main()
