from math import ceil
def data(n,k,t):
 v=k+1;a=2*n+1;b=(n*v+1)*t;L=b+2*n-1;c=v*a*t-L
 if c%v or L%v or not (a<=b<c<(a-1)*(b-1) and c>L):return
 R=(n*v+1)*c//v;E=a*b-R;Y=L//v;d=(k+n-1)//n;delta=n*(n-1)+Y
 assert R*L==c*E and E==n*L+Y
 Q=c//v;M=Q+(k-1)*(n*Q//a);Mmax=Q+(k-1)*((n*Q+a-1)//a)
 K=b-Mmax;Kmax=b-M;D=Mmax-M;q=[n//2,n-n//2]
 V=[d//2*delta+(delta//2 if d%2 else 0),d//2*delta+((delta+1)//2 if d%2 else 0)]
 gates=[delta>=n*(n+1),K>=max(n+q[i]*(k-1)+V[i] for i in range(2)),K>=2*n,K>=n+1+k*(n-1),
        M-1>=d*delta,M-Kmax>=2*n+1,2*M>=b+n*(k-1),
        all(1+(Kmax-n+qi-1)//qi+(a-n-1)*D<=M for qi in q)]
 return a,b,c,R,E,Y,d,delta,M,Mmax,K,Kmax,gates
if __name__=='__main__':
 for n,k in [(2,3),(2,4),(2,5),(2,6),(2,7),(2,10),(2,20),(2,50),(2,100),(3,4),(3,10),(4,10),(10,100)]:
  for t in range(1,100000):
   z=data(n,k,t)
   if z and all(z[-1]):print(n,k,t,z,flush=True);break
  else:print('none',n,k)
