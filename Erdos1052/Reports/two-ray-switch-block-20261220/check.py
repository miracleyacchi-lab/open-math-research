from fractions import Fraction as F
from itertools import product
a=0
for x,y,u,v,w in product((3,7,11),(13,19),(2,4,10),(2,4,10),(2,4,10)):
    p,q=x,y; f=F(p+1,p)*F(q+1,q)
    for axis,m in ((1,u),(0,v),(1,w)):
        D=(4-f)*p*q
        if axis==0:
            p=m*p-1; f*=F(p+1,p); expected=m*D-4*q
        else:
            q=m*q-1; f*=F(q+1,q); expected=m*D-4*p
        assert (4-f)*p*q==expected
        a+=1
b=0
for d0,d1,d2,l,t,k,A in product(range(1,5),range(1,5),range(1,5),(10,25),(4,10,20),range(1,9),(1,3)):
    M=F(t*d1); m0=M*d2/d1
    x=F(l*d0-d1,A); y=F(m0*d1-d2,A)
    assert x>0 and y>0
    p=m0*x-1
    for _ in range(k-1):p=M*p-1
    n=(A*p+1)//d2+1; dstar=n*d2-A*p
    K=M**k; c=F(d0*d2,d1)
    assert sum([d2*M*n,-d2*n,-c*M*K*l,c*K*l,d2*M*K,(A-d2)*K,-dstar*M,dstar-A])==0
    assert n*d2==c*K*l-d2*K-A*(K-1)/(M-1)+dstar
    b+=1
cnt=0
for x,y,z,m,n in product(range(3,10),range(3,10),(1,11,17),(2,4,10),(2,4,10)):
    f=F(x+1,x)*F(y+1,y)*(F(z+1,z) if z>1 else 1)
    D=(4-f)*x*y*z
    X=m*x-1; Y=n*y-1
    da=(4-f*F(X+1,X))*X*y*z
    db=(4-f*F(Y+1,Y))*x*Y*z
    dab=(4-f*F(X+1,X)*F(Y+1,Y))*X*Y*z
    assert dab==n*da+m*db-m*n*D+4*z
    cnt+=1
print(a,b,cnt)
