from math import gcd
def ceil(x,y):return (x+y-1)//y
for m in range(1,501):
    Y=11*m+1; a,b,c=5,55*m+3,70*m+1
    L=a+b-2; E=2*L+Y; r=a*b-E; K=r-2*c
    u,v=divmod(L,Y);j=c-K*u
    assert 4<=a<=b<c<(a-1)*(b-1) and (a*b*c+L+c-1)//(L+c)==r
    assert (u,v,j)==(5,1,1) and K*L-Y*c==3*m-1
    assert j*((Y-v)//2)<=(K-j)*min(u-2,(v+1)//2)
for U in range(5,80):
    a=2*U+1;b=U**4*100;L=a+b-2;c=(U-1)*L
    E=a*b//U;r=a*b-E;Y=E-2*L;K=r-2*c;u,v=divmod(L,Y);j=c-K*u
    assert 4<=a<=b<c<(a-1)*(b-1) and r*L==a*b*c-c*r
    assert (u,v)==(U,4*U*U-1) and K*L-c*Y==0
    assert j*((Y-v)//2)>(K-j)*min(u-2,(v+1)//2)
hits=0
for n in range(2,21):
 for p in range(2,9):
  for k in range(1,p):
   if gcd(p,k)>1:continue
   s=n+1;a=n*k+s*(p+1)+2*n+10
   D=n*(p+k)+p
   for d in range(100*a*a,100*a*a+D):
    q=k*d;Y=p*d;L=q+Y;b=L-a+2;r=a*b-n*L-Y
    if r%D:continue
    c=(p+k)*r//D;K=r-n*c;P=c-K;A=a-n*k;Q=q-s*(s-1)
    assert 4<=a<=b<c<(a-1)*(b-1) and r*L==c*(n*L+Y)
    assert Y*P==K*q and q>=a+n*k-1 and 2*n*k+p*(s+Q)<=r
    assert b>=2*n*k+p*s+Q and A>=max(s*(p+1),2*n,n+p,max(n,p)+2)
    hits+=1
    break
print("500 covered ordinary packet stress controls, 75 exact outside-cap controls,",
      hits,"perfect u=1 cohort controls; no finite rank extrapolation.")
