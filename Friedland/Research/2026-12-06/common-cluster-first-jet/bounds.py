from math import gcd,lcm

def caps(n,u,v,r):
 q,t=divmod(r,n);U,V=u-q,v-q;P=min(q,U)*min(q,V);D=U*V
 d=max(0,D-P-q*(n-2)-t)
 if not d or not t:return n*d,n*d,n*d
 A=max(0,U+V-2-P+min(q,U-1)*min(q,V-1));e1=d-min(d,A)
 w=max(0,min(U,q+1)*min(V,q+1)-P-1)
 pm=n//2 if n%2==0 else (n-3)//2
 kap=max(0,(U-1)*(V-1)-min(q+1,U-1)*min(q+1,V-1)-q*(n-2)-(t-2))
 old=(n-t)*d+t*e1
 best=old
 for p2 in range(min(pm,t//2)+1):
  p1=min(t-2*p2,n-t,pm-p2)
  best=min(best,old-p1*min(d,w)-2*p2*max(0,e1-kap))
 def E(p,k):
  a,b=max(0,U-k),max(0,V-k);l,m=min(q,a),min(q,b)
  z=0 if p==0 else l*m if p==1 else 2*l*m-max(0,2*l-a)*max(0,2*m-b)
  return max(0,a*b-z-q*(n-1-p)-(t-k))
 if n>=3:
  gain=max(0,d+e1-min(E(0,1)+E(2,0),E(0,0)+E(2,1)))
  best=min(best,old-min(t,n-t)*gain)
 new=old
 if min(U,V)>=q+1:
  M=min(n,U+V-2*q)
  for p in range(1,min(t,n//2)+1):
   L=min(n-t,p*(M-1))
   if n-p-L==1:L-=1
   if L<p:continue
   # L extra rows allocated as evenly as possible across p marked clusters
   k,s=divmod(L,p)
   G=(p-s)*min(k*d,2*q)+s*min((k+1)*d,2*q)
   new=min(new,old-G)
 return best,min(best,new),new

def main():
 N=0;zz=[0,0];ss=[0,0];improved=0;new=[];full=[]
 for a in range(3,19):
  for b in range(a,26):
   for c in range(b,min(60,(a-1)*(b-1))+1):
    if a==3 and b==c and b%2:continue
    r=(a*b*c+a+b+c-3)//(a+b+c-2);N+=1
    axes=[caps(n,u,v,r) for n,u,v in [(a,b,c),(b,a,c),(c,a,b)]]
    G=lcm(gcd(r,a),gcd(r,b),gcd(r,c));old=min(x[0] for x in axes)//G*G;cap=min(x[1] for x in axes)//G*G
    assert 0<=cap<=old
    for i,z in enumerate([old,cap]):zz[i]+=z==0;ss[i]+=z
    improved+=cap<old
    if cap==0 and old>0:new.append((a,b,c,r,old,min(x[1] for x in axes),G))
    if any(x[2]==0 and x[0]>0 for x in axes):full.append((a,b,c,r))
 print('TOTAL',N,'zeros',zz,'sums',ss,'improved',improved,'additional',len(new),'new_a>=5',sum(a>=5 for a,*_ in new));print('new',new);print('direct axis full beyond prior axis bound',len(full),full[:30])
if __name__=='__main__':main()
