import sympy as sp
z=sp.symbols("z",integer=True,nonnegative=True);k=z+6
N=192*k+157;M=N**3;G=3*N-3;D=4*N-3
h=9216*k*k+15108*k+6191;e=159*k+130;r=N*h+e
room=93*k+76;p=N-e;m=27*k+22;n=6*k+5
u=81*k+68;kap=18*k+12;g=u+kap;q=4*g+u
B=32*k+26;L=288*k+238;H=L+1;hi=4*k+3
G0=2*N-2;c0=u-B;g0=c0+kap;q0=G0-g0;R=kap+5
S=N-B-c0-10;RF=9*G0+c0+5+B+R*(u+3)+20
CE=(R+1)*B+9;P=R*(u+3)+B+67
zero=[M-D*h-(53*N-33)/16,N*M-D*r-room,p-m-n,N-6*m-5*n,e-5*m-4*n,G-q-g,M-D*h-e-q,room-n*u+m*kap,N-1-6*B,h-B*L-hi,q0-q+5*B,5*q0-4*G0-c0]
assert all(sp.expand(x)==0 for x in zero)
bounds=[N-2*R-15,N-15-c0,N-B-R-c0-10,h-RF,N*N-h-q0-CE,(N-5)*N-CE-h-q0,h-P-H-N,(28*k+25)*B-R*c0,L-(R+28*k+25+4+2+1+27+3),2*(N-18)-(H-4),3*(N-17)-(H-3),5*(N-15)-(H-1),(S-1)*(N-35)/2-(h-L+(5*H+2)/3),6*N*N-(2*N-3)*H-6*h-5-11*H-(18*N-3*H-5),18*N-3*H-5]
for b in bounds:
    f=sp.Poly(sp.expand(b),z)
    assert all(a>=0 for a in f.all_coeffs()) and f.eval(0)>0
    print(f.as_expr())
