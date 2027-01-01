import sympy as sp
z=sp.symbols('z',integer=True,nonnegative=True);k=z+20;N=64*k+30;D=4*N-3;G=3*N-3;M=N**3
h=1024*k*k+972*k+230;e=49*k+23;r=N*h+e;p=15*k+7;m=4*k+2;n=3*k+1;q=147*k+67;g=45*k+20;u=12*k+7;K=9*k-1;room=19*k+9
Bs=6*k+6;Bl=8*k+1;B=Bs+Bl;c0=4*k+6;g0=g-B;G0=2*N-2;q0=G0-g0;Rrep=2*Bl-Bs;R=K+5
Ls=64*k+31;Hs=Ls+1;Ll=80*k+39;Hl=Ll+1;hi=10*k+5;X=N-17;S=N-B-c0-14
F=13*G0+c0+5+B+R*(u+3)+20;E=(R+1)*Bl+Rrep+13;Ppre=R*(u+3)+Rrep+B+70
zeros=[M-D*h-(49*N-30)/16,N*M-D*r-room,N-13*m-4*n,e-10*m-3*n,p-3*m-n,q-3*g-u,g-3*u-K,G-q-g,M-D*h-e-q,room-n*u+m*K,4*Bs+5*Bl-N+1,u-Bl-c0,4*q0-3*G0-c0,g0-3*c0-Rrep-K,room-4*m-n,m*K+4*m+n-n*u,h-Bs*Ls-Bl*Ll-hi]
assert all(sp.expand(a)==0 for a in zeros)
checks=[N-(2*R+Rrep+18),N-Rrep-18-3*c0,N-(B+R+c0+14),h-F,N*N-h-q0-E,(N-4)*N-E-h-q0,h-Ppre-Hl-N,(5*k+8)*Bl-R*c0,Ll-(R+5*k+8+6+2+2+1+39+5),2*(X-3)-(Hs-3),2*(X-2)-(Hs-2),3*(X-1)-(Hs-1),4*(X-1)-(Hl-1),2*(X-3)-(Hl-3),(S-1)*(N-38)/2-(h-Ls+4*Hs),(S-1)*(48*k-18)/2-(h-Ll+(256*k+128))]
for w,H in [(4,Hs),(5,Hl)]:
 checks.append(w*N*N-(G0-1)*H-w*h-(w-1)-17*H-(3*w*N-3*H-(w-1)))
for a in checks:
 pol=sp.Poly(sp.expand(a),z);assert pol.eval(0)>0 and all(c>=0 for c in pol.all_coeffs());print(pol.as_expr())
print('guards',[sp.expand(x) for x in (Bl-Bs,room,D-room,hi,B-hi,g0-6,G0-3*g0-6,S-1-(13+39+5*k+8+10),12*N-3*Hs-3,15*N-3*Hl-4,(B-2)/2-5)])
print('k20',[x.subs(z,0) for x in (N,h,e,r,room,m,n,Bs,Bl,B,c0,K,R,Rrep,Ls,Hs,Ll,Hl,S)])
Sj=N*N*(4*Bs+5*Bl)-(2*N-3)*h-h*(4*Bs+5*Bl)-(3*Bs+4*Bl)
assert sp.expand(N*N-h-q0+Sj-r)==0
