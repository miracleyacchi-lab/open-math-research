from fractions import Fraction as F
from math import ceil, floor
from random import Random

rows = [(19,2,F('1.126'),F('.189'),F('.691'),F('.287')),
        (15,3,F('1.159'),F('.213'),F('.656'),F('.328')),
        (13,5,F('1.185'),F('.223'),F('.6348'),F('.388'))]
rng=Random(85858)
total=0
for C,q,h,g,xi,u0 in rows:
    A=C*q
    p0=(1-g-F(1,A))/2
    ell=2-F(2,A)
    assert (h-1)*(1-F(2,C))-F(2,C) > (1+F(2,C))/(q*(2*A-2))
    assert g-F(2,A)*(1+g)>=h-1
    assert F(C,C+2)>1-(1-xi)**2 and xi>F(1,2) and xi**2>F(2,A)
    assert (h-F(1,4*q))*u0<xi*(h-F(1,q))
    assert 2*(h-F(1,4*q))*u0/ell<h
    psi=xi*(1-F(1,q))-h*u0+(u0/ell)*((h-F(1,4*q))*u0-xi*(h-F(1,q)))
    assert psi>0
    assert max(h/C+xi+F(3,A),h/C+xi/2+u0+F(3,2*A))<1
    if C==19:
        k=F('.520')-F(1,A)
        loss=F('.211')**2/2+F('.211')/22
        assert F('.211')**2>loss
        assert min(p0*(F(3,2)*(F('.789')-F(1,11))-F(1,2)),p0*(1-p0)-loss)*u0>h/C
        assert F('.789')<F(15,19) and F('.520')<F(15,19)*xi
    else:
        k=F('.65')-F(1,A)
        assert p0*(1-p0)*u0>h/C
        assert (1-F(4,C))*(q-1)>1
        assert (1-F(4,C))*(q-1)*xi>F('.65')
    assert min(k*p0/2,k*k/4)>h/C
    n=0
    for _ in range(6000):
        a=rng.randint(A,2000)
        b=rng.randint(a,a*a//A)
        N=a*b; L=a+b-2
        clo=max(b+1,ceil(F(C*b*b,a)))
        chi=min((a-1)*(b-1)-1,N//q-L)
        if clo>chi:continue
        c=rng.randint(clo,chi)
        r=ceil(F(N*c,L+c)); E=N-r; Q=F(E,L); X=F(b,a)
        if Q<q: continue
        assert r-a > xi*a*(L-xi*a)
        for m in (1,max(1,ceil(u0*a)-1),ceil(u0*a),L-1):
            if m<u0*a:
                assert ceil((h*Q*m+ceil(xi*a))/m)+m<a
            else:
                M=min(floor(F('.789')*m),floor(F('.52')*a)) if C==19 else min(m,floor(F('.65')*a))
                e=min(m,ceil(xi*a))
                z=F(M,m); pp=(1-g-F(1,A)/X)/(1+X)
                x=min(z,pp); y=min(z,1-pp)
                mu=m*m*(x*y-(x+y-z)**2/2+(x+y-z)/(2*m))
                assert mu>=h*Q*m and (1-F(2*L,c))*(Q-1)*e>M
        n+=1
    total+=n
    print(dict(C=C,Qmin=q,shape_arithmetic_controls=n,psi=str(psi)))
for u in range(5,1005):
    a,b,c=5,2*u,2*u+1; L=a+b-2;r=ceil(F(a*b*c,L+c))
    assert b<c<L and c<(a-1)*(b-1) and r==5*u-2
    assert r//b==r//c==2
    assert (3*b-r)*(3*c-r)-3*r==(u-4)**2>0
for a,t,threshold in [(5,11,82000),(6,16,339000)]:
    q=2*t;e=q+1;C0=(a*e)**2//4
    assert C0*(1+e)+q+e*(a-1)*q<threshold
print(dict(total_shape_arithmetic_controls=total,architecture_identity_controls=1000,radial_gate_controls=2,actual_tangent_rank_tests=0))
