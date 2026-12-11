"""Largest axis exact 2/3 support arithmetic, within local theorem regime."""
def criterion(a,b,c):
    assert 5<=a<=b<c<(a-1)*(b-1)
    r=(a*b*c+a+b+c-3)//(a+b+c-2);L=a+b-2;rho=a*b-r
    n2=(2*rho+L-1)//L;n3=(3*rho+L-1)//L
    assert 2<=n2<=a and n3>=3
    if 2*n3>3*a-2:return None
    Qmin=c%2;Qmax=c//3
    if (Qmax-c)%2:Qmax-=1
    Q=Qmin if 2*n3>=3*n2 else Qmax;P=(c-3*Q)//2
    cost=P*n2+Q*n3
    assert cost==min(((c-3*q)//2)*n2+q*n3 for q in range(Qmin,Qmax+1,2))
    return r,n2,n3,P,Q,cost
if __name__=='__main__':
    for m in range(1000):
        b=6*m+9;c=12*m+15;z=criterion(5,b,c)
        assert z[-1]==z[0]==20*m+25
    print('all-odd family arithmetic 1000 controls')
