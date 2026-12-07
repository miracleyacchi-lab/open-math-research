from scan import cd
nchecks=0
for a in range(4,51):
 for u in range(1,a-2):
  for n in (1,2,3,10,100,1000):
   e=a+u-1;b=a+2*u+n*e;d=b-u-1;S=a+b-2;D=S+d;r=a*b-D;c=r*S//D;k=r-c;F=r-2*k;W=k-F
   assert d+u==b-1 and D==2*d+e and 2*u<e<d and d-e==n*e
   assert 4<=a<=b<=c<=(a-1)*(b-1) and r==cd(a*b*c,S+c)
   assert 3+2*n<=b and r*d<=k*D
   if F>0:assert W>=F*n
   else:assert r<=2*k
   nchecks+=1
print('ALL_FAMILY_ARITHMETIC',nchecks)
for a,u,n in [(5,1,1),(6,2,2),(10,3,5),(30,12,10)]:
 e=a+u-1;b=a+2*u+n*e;d=b-u-1;S=a+b-2;D=S+d;r=a*b-D;c=r*S//D
 print((a,b,c,r),'e,u,n',e,u,n)
