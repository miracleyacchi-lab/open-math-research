from math import ceil
count=0
for n in range(2,24):
 for a in [2*n+2,2*n+3,3*n+7]:
  M=a-n;N=a-2
  for Y in range(2,a+n):
   for offset in (0,12345,987654):
    b=100*a*a*(n+Y)**2+offset;L=b+N;E=n*L+Y;r=a*b-E
    c0=max(b+1,((r-1)*L)//(E+1)+1)
    c1=min((a-1)*(b-1)-1,(r*L)//E)
    for c in set([c0,c1,(c0+c1)//2]):
     if not c0<=c<=c1:continue
     assert (a*b*c+L+c-1)//(L+c)==r
     K=r-n*c;P=c-K;h=(P+K-1)//K
     assert n*K>=Y*M and P>=2*K and K>=3
     assert Y*h<=b-n-1 and Y*h<=L-Y
     f=2*n*h+n+1
     assert f<r and f+n*n+(n+1)**2<(a-n-1)*(b-n-1)
     count+=1
print(count,"exact admissible arithmetic controls, not tangent rank experiments.")
