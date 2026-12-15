from math import ceil
def data(n,k,t):
 v=k+1;a=2*n+1;b=(n*v+1)*t;L=b+2*n-1;c=v*a*t-L
 if c%v or L%v or not (a<=b<c<(a-1)*(b-1) and c>L): return
 R=(n*v+1)*c//v;E=a*b-R;Y=L//v;d=(k+n-1)//n;delta=n*(n-1)+Y
 assert R*L==c*E and E==n*L+Y
 q=c//v;M=q+(k-1)*(n*q//a);Mmax=q+(k-1)*((n*q+a-1)//a);K=b-Mmax;Kmax=b-M;D=Mmax-M
 # A conservative bound on how many already independent low labels are per source.
 F=Kmax-n*k+(d-2)*delta+n*n
 fixed=k+(F+n-1)//n
 gates=[delta>=n*(n+1),K>=n*k+d*delta,K>=2*n+((d-1)*delta+n-1)//n,
        M-1>=d*delta,2*M>=b+n*(k-1),fixed+n*D<=M]
 return (a,b,c,R,E,Y,d,delta,M,Mmax,K,Kmax,fixed,gates)
if __name__=='__main__':
 for n,k in [(2,4),(3,4),(3,5),(3,7),(3,10),(3,30),(4,5),(4,10),(5,30),(10,100)]:
  for t in range(1,100000):
   z=data(n,k,t)
   if z and all(z[-1]):print(n,k,t,z);break
  else:print('none',n,k)
