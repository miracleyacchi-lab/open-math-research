from fractions import Fraction as F
for s in range(2,6):
 t=s+1;J0=t*(t-1)+1
 assert F(t*t,J0)+F(s*s,2)<=F(36,31)+F(25,2)
 coef=20*(1-F(4,J0))-(t+F(t,J0)+F(s,2)+2)
 assert coef*78>12
 print('s',s,'varying-ratio lower coefficient',coef)
for s,c in [(2,66092),(3,49070),(4,38941),(5,32279)]:
 a,b=200,1000;L=a+b-2;r=(a*b*c+L+c-1)//(L+c);E=a*b-r
 J=(s+1)*L-E;W=s*(s-1);q,rho=divmod(L,J);u=(s+1)*c-r;v=c-u
 assert 4<=a<=b<c<(a-1)*(b-1) and s*L<E<(s+1)*(L-s)
 assert rho>0 and J-rho<=q*W+2 and v<u*((L-1)//J)
 print('strict negative example',s,a,b,c,'J,q,rho',J,q,rho,'u,v',u,v,'sigma',r*L-c*E)
print('PASS: arithmetic checks; general negative proof is in PROOF.md')
