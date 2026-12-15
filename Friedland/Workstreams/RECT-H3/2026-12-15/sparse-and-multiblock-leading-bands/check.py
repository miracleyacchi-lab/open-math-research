"""Arithmetic stress controls, not numerical proof of tangent ranks."""
for n in range(2,251):
 for T in [2*n,2*n+2,4*n+4]:
  a,b,c=2*n+2,(2*n+1)*T,(2*n+3)*T-2*n
  L=a+b-2;Y=L//2;E=n*L+Y;r=a*b-E
  K=r-n*c;P=c-K;f=3*n+1
  assert 4<=a<=b<c<(a-1)*(b-1) and (a*b*c+L+c-1)//(L+c)==r
  assert K==P==c//2 and r*L==c*E and b>=3*n+1 and Y<=b-n-1 and L-Y>=n*(n+1)
  assert (a-n-1)*(b-n-1)>f+n*n+(n+1)**2 and f<=r
for n in range(40,1001):
 a,b,c=2*n+1,4*n*n,4*n*n+1
 L=a+b-2;r=(a*b*c+L+c-1)//(L+c);E=a*b-r
 Y=E-n*L;K=r-n*c;u,v=divmod(L,Y);j=c-K*u
 assert 4<=a<=b<c<(a-1)*(b-1) and u==4 and j>0
 assert Y==n*n+(n*n-n)//(4*n+1) and n-1<v<=n+7 and j*Y<=K*v
 V=(v+1)//2
 assert n>=6 and (n-6)**2>=36*V and Y-v>v+2
 assert Y+7*n+1<b and 2*(Y+v+1)<=L-4*n+2
print("747 half-offset and 961 four-target arithmetic controls; no tangent-rank scan.")
