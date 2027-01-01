import sympy as sp
z=sp.symbols('z',integer=True,nonnegative=True);k=z+6
N=64*k+55;D=4*N-3;M=N**3;G=3*N-3
h=1024*k*k+1772*k+766;e=45*k+39;r=N*h+e;p=N-e
m=7*k+7;n=5*k+2;q=135*k+114;g=57*k+48;u=21*k+18;kap=15*k+12;R=kap;v=g
B=16*k+13;LE=B+2;c0=5*k+3;Rrep=B+4;g0=g-B;G0=2*N-2;q0=G0-g0
L=64*k+58;H=L+1;hi=12*k+12;X=N-12;S=N-B-c0-11
F=7*G0+c0+3+B+R*(u+3)+22;E=(R+1)*LE+Rrep+8;Ppre=R*(u+3)+Rrep+B+42
zero=[M-D*h-(45*N-27)/16,p-(19*k+16),N-7*m-3*n,e-5*m-2*n,q-2*g-u,g-2*u-kap,G-q-g,M-D*h-e-q,D*r-N*M-v,v-m*kap+n*u,G-v-q,(m-1)*kap-(n+2)*u,N-4*B-3,u-LE-c0,3*q0-2*G0-c0,2*c0+Rrep+kap-g0,h-B*L-hi]
assert all(sp.expand(x)==0 for x in zero)
checks=[N-(2*R+Rrep+13),N-Rrep-13-2*c0,N-(B+R+c0+11),h-F,N*N-h-q0-E,(N-4)*N-E-h-q0,h-Ppre-H-3*N,(5*k+4)*B-R*c0,L-(R+2+5*k+4+4+2+1+21+5+3),2*(X-3)-(H-3),2*(X-2)-(H-2),3*(X-1)-(H-1),(S-1)*(N-32)/2-(h-L+(144*k+133))]
for w in [4,6]:
 checks.append(w*N*N-(G0-1)*H-w*h-(w-1)-10*H-(3*w*N-3*H-(w-1)))
for b in checks:
 P=sp.Poly(sp.expand(b),z);assert P.eval(0)>0 and all(c>=0 for c in P.all_coeffs());print(P.as_expr())
print('guards',[(sp.expand(x),x.subs(z,0)) for x in (v,D-v,c0,g0-2,G0-2*g0-2,hi,B-hi,12*N-3*H-3,2*(B-1)-2*R,2*(B-1)-R,S-1-32)])
print('k6',[x.subs(z,0) for x in (N,h,e,r,v,m,n,R,B,LE,c0,Rrep,L,H,S)])
