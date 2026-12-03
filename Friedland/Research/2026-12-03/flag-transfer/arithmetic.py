def check(a,b,c,r):
 s=a+b-2;u=s//4;l=r//(3*u-1)
 assert s==4*u and a>=7 and b>=max(a,3*a-10) and b<=c<=(a-1)*(b-1)
 assert l>=2 and r==(a-3)*(b-3)+1 and c==l*u and r==l*(3*u-1)
 assert a*b*c==r*(s+c) and r==3*c-l
 assert (a-2)*(b-2)-(r-2)==4*(u-1)+2
 assert (a-3)*(b-3)-(r-3)==2
 assert a-2>=5 and b-2>=3*(u-1)
 assert 4*(u-1)+2>6
 assert l*(4*(u-1)+2)+2*(u-1)*l==2*l+6*(u-1)*l
check(7,11,12,33)
for n in range(1,10001):
 l=4*n+1;a=3*n+4;b=36*n*n+53*n+10;u=9*n*n+14*n+3;c=l*u;r=l*(3*u-1)
 check(a,b,c,r)
print('10001 exact arithmetic instances checked (one small example, n=1..10000); mathematical proof independent')
