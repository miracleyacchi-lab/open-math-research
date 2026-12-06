from math import gcd,lcm

def data(n,u,v,r):
 q,t=divmod(r,n); U,V=u-q,v-q; D=U*V
 p0=min(q,U)*min(q,V)
 d=max(0,D-p0-q*(n-2)-t)
 A=max(0,U+V-2-p0+min(q,U-1)*min(q,V-1))
 w=max(0,min(U,q+1)*min(V,q+1)-p0-1)
 P=min(t,n-t,n//2 if n%2==0 else (n-3)//2)
 S=t-P
 assert P>=0 and 2*P+S<=n and (n-2*P)!=1
 gain=t*min(d,A)+P*min(d,w)
 return n*d-t*min(d,A),n*d-gain,(q,t,U,V,d,A,w,P,S)

def main():
 total=improved=0;zeros=[0]*4;sums=[0]*4;new=[];new5=[]
 for a in range(3,19):
  for b in range(a,26):
   for c in range(b,min(60,(a-1)*(b-1))+1):
    if a==3 and b==c and b%2:continue
    total+=1;r=(a*b*c+a+b+c-3)//(a+b+c-2)
    caps=[data(n,u,v,r) for n,u,v in [(a,b,c),(b,a,c),(c,a,b)]]
    old=min(x[0] for x in caps);newcap=min(x[1] for x in caps)
    G=lcm(gcd(r,a),gcd(r,b),gcd(r,c));oldg=old//G*G;newg=newcap//G*G
    assert 0<=newcap<=old
    for i,x in enumerate([old,newcap,oldg,newg]):sums[i]+=x;zeros[i]+=x==0
    improved+=newg<oldg
    if newg==0 and oldg>0:
     new.append((a,b,c,r,oldg,newcap,G));new5+= [(a,b,c)] if a>=5 else []
 print('TOTAL',total,'zero counts',zeros,'sums',sums,'improved rounded',improved,'additional zero',len(new),'a>=5',len(new5));print('examples',new[:20])
if __name__=='__main__':main()
