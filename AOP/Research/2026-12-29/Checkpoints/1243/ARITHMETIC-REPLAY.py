import sympy as sp
z=sp.symbols('z',integer=True,nonnegative=True);Q=sp.Rational
allchecks=0
for rr in (13,29):
 for mod in range(3):
  k0=(1_000_000-rr+63)//64;k0+=(mod-k0)%3
  k=k0+3*z;N=64*k+rr;D=4*N-3;G=3*N-3;M=N**3
  h=(16*N*N+12*N-44)/64
  if rr==13:
   e=53*k+11;p=11*k+2;m=9*k+3;n=2*k-1;q=159*k+30;g=33*k+6;u=27*k+6;kap=6*k;v=33*k+6
  else:
   e=53*k+24;p=11*k+5;m=9*k+4;n=2*k+1;q=159*k+70;g=33*k+14;u=27*k+14;kap=6*k;v=-(31*k+14)
  R0=kap+5;rem=(64*k0+rr-1)%6;B=(N-1-rem)/6;LE=B+rem;c0=u-LE;g0=g-B;q0=2*N-2-g0
  zeros=[N-6*m-5*n,e-5*m-4*n,p-m-n,q-4*g-u,g-u-kap,G-q-g,M-D*h-e-q,D*(N*h+e)-N*M-v,v-m*kap+n*u,g0-c0-kap-rem,5*q0-4*(2*N-2)-c0]
  zeros += [v-g,(m-1)*kap-(n+1)*u] if rr==13 else []
  assert all(sp.expand(x)==0 for x in zeros)
  bounds={
   'R0':Q(3,32)*N+5-R0,'u_low':u-(Q(421,1000)*N-20),'u_hi':Q(422,1000)*N+20-u,
   'c0_low':c0-(Q(254,1000)*N-25),'c0_hi':Q(256,1000)*N+25-c0,
   'g0_low':g0-(Q(347,1000)*N-30),'g0_hi':Q(351,1000)*N+30-g0,
   'q0':q0,'q0_hi':2*N-2-q0,'prior':c0-5,'path':2*N-2-4*g0-5,'path2':g0-5,
   'row_occ':Q(188,1000)*N+30-(2*R0+rem+16),'row_ok':N-(2*R0+rem+16),
   'XP':N-rem-16-c0,'B_occ':Q(518,1000)*N+50-(B+R0+c0+15),'B_ok':N-B-R0-c0-15,
   'force':Q(41,1000)*N*N+50*N-(9*(2*N-2)+c0+5+B+R0*(u+3)+30),
   'excl':Q(17,1000)*N*N+30*N-((R0+1)*LE+rem+10),
   'h_lo':h-N*N/4,'h_hi':N*N/4+N-h,
   'H0_completion':(N-5)*N-((R0+1)*LE+rem+10)-h-q0,
   'radial_compl':N*N-h-q0-((R0+1)*LE+rem+10),
   'Ppre':Q(41,1000)*N*N+50*N-(R0*(u+3)+B+4+70),
   'Hall':h-(R0*(u+3)+B+4+70)-(Q(3,2)*N+20)-5*N,
   'safe':N-B-c0-15-(Q(576,1000)*N-40),
   'hj_min':6*h-(N-1)*(Q(3,2)*N+Q(3,2)),
   'hj_max':(Q(3,2)*N+19)*B-h,
   'extra_ceil':4*(B-1)-rem*R0,'root_ceil':B-R0,'branch_ceil':B-1-R0,
   'C0role':(Q(25,100)*N+100-R0-4-4-1-1-27-rem-5-1)*B-R0*c0,
   'otherpairs':(B-2)/2-25,'safe_slots':3*((N-B-c0-15-1)/2)-50,
   'exceptional':2*(N-15-4)-(Q(3,2)*N+20-4),'special':5*(N-15-1)-(Q(3,2)*N+20-1),
   'safe_total':(Q(288,1000)*N-21)*(N-50)-(Q(287,1000)*N*N-50*N),
   'safe_required':Q(287,1000)*N*N-50*N-(N*N/4+4*N),
   'neutral':(6*(N*N-(N*N/4+N)-3*N)-(2*N+5)*(Q(3,2)*N+20))-(Q(3,2)*N*N-100*N-1000),
   'nres':18*N-3*(Q(3,2)*N+20)-5,'room':(v if rr==13 else -v),
   'room_hi':D-(v if rr==13 else -v),'allocator':(5*(m+n)+v if rr==29 else q0)}
  bad=[]
  for nm,expr in bounds.items():
   poly=sp.Poly(sp.expand(expr),z)
   if not all(x>=0 for x in poly.all_coeffs()):bad.append((nm,poly.as_expr()))
   else:allchecks+=1
  assert not bad
  print(rr,mod,'k0',k0,'N0',N.subs(z,0),'rem',rem,'zeros',len(zeros),'checks',len(bounds),'bad',bad)
print('all nonnegative polynomial coefficient checks',allchecks)
