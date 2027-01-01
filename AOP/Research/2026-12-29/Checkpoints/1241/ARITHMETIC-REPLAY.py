import sympy as s
z=s.symbols('z',integer=True,nonnegative=True); k=z+6
N=64*k+7;M=N**3;G=3*N-3;D=4*N-3
h=1024*k**2+236*k+13;e=45*k+5;r=N*h+e;room=7*k+1
m=7*k+1;n=5*k;p=N-e;q=135*k+13;g=57*k+5;u=21*k+3;kap=15*k-1;R=kap+1
B=16*k+1;LE=B+2;c0=5*k;G0=2*N-2;g0=g-B;q0=G0-g0
Rrep=B+4;L=64*k+10;H=L+1;hi=12*k+3;X=N-11;S=N-B-c0-10
A=2*R+Rrep+12;Bo=B+R+c0+10;F=7*G0+c0+3+B+R*(u+3)+20
E=(R+1)*LE+Rrep+7;Ppre=R*(u+3)+Rrep+B+40
zeros=[M-D*h-(45*N-27)/16,N*M-D*r-room,p-19*k-2,N-7*m-3*n,e-5*m-2*n,q-2*g-u,G-q-g,g-2*u-kap,M-D*h-e-q,room-n*u+m*kap,room-m,m*R-n*u,N-1-4*B-2,u-LE-c0,q0-q+3*B+2,g0-2*c0-Rrep-kap,3*q0-2*G0-c0,h-B*L-hi]
assert all(s.expand(a)==0 for a in zeros)
bounds=[N-A,N-Rrep-12-2*c0,N-Bo,h-F,N*N-h-q0-E,(N-4)*N-E-h-q0,h-Ppre-H-3*N,5*k*B-R*c0,L-(R+2+5*k+4+2+1+21+5+3),2*(X-3)-(H-3),2*(X-2)-(H-2),3*(X-1)-(H-1),(S-1)*(N-29)/2-(h-L+(144*k+25))]
for w in [4,6]:
 bounds.append(w*N*N-(G0-1)*H-w*h-(w-1)-10*H-(3*w*N-3*H-(w-1)))
for a in bounds:
 f=s.Poly(s.expand(a),z);assert f.eval(0)>0 and all(co>=0 for co in f.all_coeffs());print(f.as_expr())
print('guards',[(s.expand(x),x.subs(z,0)) for x in (D-room,N-e-1,5*k,hi,B-hi,12*N-3*H-3,g0-2,G0-2*g0-2)])
print('k6',[x.subs(z,0) for x in (N,h,e,r,room,m,n,R,LE,c0,B,L,H,S)])
