"""Pure exact arithmetic. No finite tangent rank inference."""
from collections import Counter
def ceil(n,d):return (n+d-1)//d
def B(n,Y):
    A=6*n*Y+3
    return max(100*n*Y**3,n*(n+1)+2*Y,ceil(A*Y*(n*(A-2)+Y),n)+100*(n+Y)**2)
hits=Counter()
for n in range(2,25):
 for Y in range(1,51):
  A=6*n*Y+3
  for a in {2*n+1,2*n+2,A-1,A,A+1,max(2*n+1,Y-n-1)}:
   if a<2*n+1:continue
   for b in [B(n,Y),B(n,Y)+37,max(B(n,Y),a+1)+n*Y]:
    if b<a:continue
    L=a+b-2; E=n*L+Y;r=a*b-E; N=a-2;M=a-n
    c0=max(b+1,(r-1)*L//(E+1)+1)
    c1=min((a-1)*(b-1)-1,r*L//E)
    for c in {c0,c1,(c0+c1)//2}:
     if c<c0 or c>c1:continue
     assert (a*b*c+L+c-1)//(L+c)==r
     K=r-n*c;P=c-K;u,v=divmod(L,Y);sig=K*L-c*Y
     assert 2*n+1<=a and K>0 and sig>=0 and P>=2*K
     if a>=A:
      assert a*b>5*E and (a-n-1)*(b-n-1)>2*n*L+n+1+n*n+(n+1)**2
      hits["large"]+=1
     elif Y<=a+n-1:
      h=ceil(P,K);f=n*h+n+1
      assert n*K>=Y*M and Y*h<=min(L-Y,b-n-1)
      assert (a-n-1)*(b-n-1)>f+n*n+(n+1)**2
      hits["safe"]+=1
     elif n>=3:
      assert u>=max(9,ceil(Y,2)+2)
      assert (a-n-2)*(b-n-2)>n*u+Y+3*n+1+n*n+4+(n+1)**2
      hits["peeled"]+=1
     else:
      assert u>=max(5,ceil(Y,2)+2)
      hits["pair-packet"]+=1
print(dict(hits),"are exact arithmetic controls, not rank samples.")
