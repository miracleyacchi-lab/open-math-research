import sympy as sp
z=sp.symbols('z',integer=True,nonnegative=True);Q=sp.Rational;tot=0
for parity in (0,1):
 k0=(1000000-2+63)//64;k0+=(parity-k0)%2;k=k0+2*z;N=64*k+2;D=4*N-3;G=3*N-3;M=N**3
 h=1024*k*k+76*k+1;e=33*k+1;p=N-e;m=2*k;n=k+1;q=99*k+2;g=93*k+1;u=6*k+1;K=3*k-14;room=35*k+1
 Bl=5*k+1 if parity==0 else 5*k;Bs=(N-1-3*Bl)/2;B=Bs+Bl;c0=u-Bl;G0=2*N-2;g0=g-B;q0=G0-g0;Rrep=14*Bl-Bs;R=K+18
 Ls=N/2;Hs=Ls+1;Ll=Q(3,4)*N+Q(1,2);Hl=Ll+1;hi=h-Bs*Ls-Bl*Ll;S=N-B-c0-18;X=N-21
 zeros=[h-(16*N*N+12*N-24)/64,M-D*h-(33*N-18)/16,N-31*m-2*n,e-16*m-n,p-15*m-n,q-g-u,g-15*u-K,G-q-g,M-D*h-e-q,N*M-D*(N*h+e)-room,room-n*u+m*K,2*Bs+3*Bl-N+1,2*q0-G0-c0,g0-15*c0-Rrep-K,room-17*m-n,m*K+17*m+n-n*u,Rrep-(Q(91,2)*k+15 if parity==0 else Q(91,2)*k-Q(1,2))]
 assert all(sp.expand(a)==0 for a in zeros)
 F=17*G0+c0+5+B+R*(u+3)+30;E=(R+1)*Bl+Rrep+17;Ppre=R*(u+3)+Rrep+B+100
 safecap=(Q(2615,10000)*N-26)*(N-60)-(Q(12,1000)*N+40)*(N/2+40)
 checks={'room':room,'room_hi':D-room,'K':K,'hlo':h-N*N/4,'hhi':N*N/4+N-h,'hi':hi,'hi_lt':B-hi,'m_n':m-n,'Bl_lo':Bl-Q(78,1000)*N+2,'Bl_hi':Q(79,1000)*N+2-Bl,'Bs_lo':Bs-Q(382,1000)*N+2,'Bs_hi':Q(383,1000)*N+2-Bs,'Bhi':Q(462,1000)*N+2-B,
 'c0lo':c0-Q(15,1000)*N+2,'c0hi':Q(16,1000)*N+2-c0,'Rhi':Q(47,1000)*N+5-R,'uhi':Q(94,1000)*N+2-u,'rep':Q(712,1000)*N+20-Rrep,'P15':Q(235,1000)*N+15-15*c0,
 'match5':5*Bl-Bs,'rep_pos':Rrep,'g0':g0,'q0_c0':q0-c0,'g0_G0':G0-g0,'q0_G0':G0-q0,'c0_2':c0-2,
 'A_bound':Q(806,1000)*N+52-(2*R+Rrep+22),'A_fit':N-(2*R+Rrep+22),'XP_bound':Q(947,1000)*N+57-(15*c0+Rrep+22),'XP_fit':N-15*c0-Rrep-22,
 'B_bound':Q(525,1000)*N+27-(B+R+c0+18),'B_fit':N-B-R-c0-18,'Slo':S-Q(523,1000)*N+50,'Shi':Q(524,1000)*N+50-S,
 'F_bound':Q(5,1000)*N*N+50*N-F,'E_bound':Q(4,1000)*N*N+5*N-E,'h_force':h-F,'S0':N*N-h-q0-E,'H0':(N-4)*N-E-h-q0,'P_bound':Q(5,1000)*N*N+50*N-Ppre,'Hall':h-Ppre-Hl-N,
 'named':(Q(58,1000)*N+100-R-6-2-14-1-51-10-1)*Bl-R*c0,'named_own':Ll-(Q(58,1000)*N+100),'probe':(Q(11,1000)*N+15)*Bl-R*c0,'safe_own':(S-1)/2-(Q(11,1000)*N+100),
 'otherpairs':(B-2)/2-2,'short_t2':X-2-(Hs-2),'short_t1':X-1-(Hs-1),'long_t2':X-2-(Hl-2),'long_t1':2*(X-1)-(Hl-1),
 'long_twocount':2*((N-4)/2)-(Hl-1),'long_basecount':(Ll-1)-(N-2)/2,
 'elevated':Q(12,1000)*N+40-(S/2-N/4+6),'Safecap':safecap-(Q(2555,10000)*N*N-1000*N),
 'Safereq':Q(25,100)*N*N+10*N-(h+32*(N/4+1)+1),'Safegap':Q(2555,10000)*N*N-1000*N-(Q(25,100)*N*N+10*N),
 'Sshort':(S-1)/2*(N-60)-(Q(25,100)*N*N+10*N),
 'neutralShort':2*(N*N-h-3*N)-(2*N-6+33)*Hs-(N*N/2-100*N-1000),
 'neutralLong':3*(N*N-h-3*N)-(2*N-6+33)*Hl-(N*N/2-100*N-1000),
 'nresShort':6*N-3*Hs-1,'nresLong':9*N-3*Hl-2}
 bad=[]
 for nm,x in checks.items():
  pol=sp.Poly(sp.expand(x),z)
  if not all(a>=0 for a in pol.all_coeffs()):bad.append((nm,pol.as_expr()))
  else:tot+=1
 assert not bad
 print(parity,'N0',N.subs(z,0),'identities',len(zeros),'bounds',len(checks),'bad',bad)
 print('N0 vals',[x.subs(z,0) for x in (k,N,Bs,Bl,B,c0,Rrep,g0,q0,room,hi,S)])
print('passed',tot)
