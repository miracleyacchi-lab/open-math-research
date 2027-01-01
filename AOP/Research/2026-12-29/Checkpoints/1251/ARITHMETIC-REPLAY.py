import sympy as sp
z=sp.symbols('z',integer=True,nonnegative=True);Q=sp.Rational;total=0
for rr in [1,49]:
 for mod in range(3):
  k0=(1_000_000-rr+63)//64;k0+=(mod-k0)%3;k=k0+3*z;N=64*k+rr;D=4*N-3;G=3*N-3;M=N**3
  h=(16*N*N+12*N-28)/64
  if rr==1:e=37*k+1;p=27*k;m=10*k+1;n=7*k-2;q=111*k;g=81*k;u=30*k;K=21*k;v=81*k;delta=q
  else:e=37*k+29;p=27*k+20;m=10*k+9;n=7*k+2;q=111*k+83;g=81*k+61;u=30*k+22;K=21*k+17;v=145*k+109;delta=47*k+35
  rem=(64*k0+rr-1)%3;B=(N-1-rem)/3;LE=B+rem;c0=u-LE;g0=g-B;q0=2*N-2-g0;Rrep=B+2*rem;Sdim=(m-1)*K;Pdim=(n+2)*u
  zeros=[N-5*m-2*n,e-3*m-n,p-2*m-n,q-g-u,g-2*u-K,G-q-g,M-D*h-e-q,D*(N*h+e)-N*M-v,v-m*K+n*u,delta-G+v,Sdim-Pdim-q+delta,g0-2*c0-Rrep-K,2*q0-(2*N-2)-c0,q-delta-(N-1 if rr==49 else 0)]
  assert all(sp.expand(x)==0 for x in zeros)
  H=Q(3,4)*N+10;Hlo=Q(3,4)*N-10;X=N-50
  Fpair=K*(u+3)+4*(2*N-2)+c0+B+30;Epair=(K+1)*LE+Rrep+6
  Ppair=K*(u+3)+Rrep+B+60;Vem=Q(268,1000)*N
  Fa=30*(2*N-2)+q0+B+25;Ea=31+Rrep+(N-1-B)+B;Pa=q+K+Rrep+B+1000
  qNlo=Hlo-1-(B-1);qNhi=H-1-(B-1)
  bounds={
   'v':v,'vhi':D-v,'delta':delta,'delta_hi':q-delta,'Pdim':Pdim-delta,'Sdim':Sdim-q,'ncent':m-2-10,
   'ulo':u-Q(468,1000)*N+20,'uhi':Q(469,1000)*N+20-u,'Klo':K-Q(328,1000)*N+20,'Khi':Q(329,1000)*N+20-K,'Ke':Q(21,64)*N+18-K,
   'clo':c0-Q(134,1000)*N+25,'chi':Q(136,1000)*N+25-c0,'glo':g0-Q(931,1000)*N+60,'ghi':Q(934,1000)*N+60-g0,
   'rep':N/3+4-Rrep,'q0hi':Q(1069,1000)*N+60-q0,'q0_c0':q0-c0,'G0_q0':2*N-2-q0,
   'C0alloc':4*K-q0,'Balloc':2*K-B,'Vem':Vem-q0/4-1,
   'A_pair':Q(95,96)*N+52-(2*K+Rrep+12),'A_pair_fit':N-(2*K+Rrep+12),'XP_pair':N-Rrep-12-2*c0,
   'B_pair':Q(799,1000)*N+60-(B+K+c0+4+1+rem+1),
   'B_pair_fit':N-(B+K+c0+4+1+rem+1),'F_pair':Q(156,1000)*N*N+50*N-Fpair,'E_pair':Q(111,1000)*N*N+30*N-Epair,
   'h_pair':h-Fpair,'s0_pair':N*N-h-q0-Epair,'H0_pair':(N-5)*N-Epair-h-q0,'P_pair':Q(156,1000)*N*N+50*N-Ppair,'Hall_pair':h-Ppair-H-3*N,
   'named_pair':(Q(47,100)*N+100-K-3-6-2-1-12-5-3-1)*B-K*c0,'h_j_named':Hlo-(Q(47,100)*N+100),
   'A_B_fit':N-B-Vem-31,'A_rootfit':N-B-31-K-1,'A_A_fit':N-45-Rrep-2*c0,'A_A_bound':(Q(1,3)+Q(272,1000))*N+100-45-Rrep-2*c0,
   'A_F':63*N+1000-Fa,'A_E':2*N+1000-Ea,'A_h':h-Fa,'A_s0':N*N-h-q0-Ea,'A_H0':(N-7)*N-Ea-h-q0,
   'A_pre':4*N+1000-Pa,'A_Hall':h-Pa-H-N,'A_named':(120-(3+rem-1)-5-1-90-5-2)*B-q0-K,
   'SAFE_A':N-B-Vem-31-Q(39,100)*N,'SAFE_pair':N-B-c0-4-1-rem-1-Q(39,100)*N,
   'hlo':h-N*N/4,'hhi':N*N/4+N-h,'H_hi':(H-1)*B-h,'H_lo':h-B*(Hlo+1),
   'qNlo':qNlo-(Q(5,12)*N-12),'qNhi':Q(5,12)*N+12-qNhi,
   'ownSAFE':qNlo-Q(38,100)*N,'unusedA':X-(H-1)-2,
   'roster':(Q(5,8)*N-71)*(Q(11,24)*N-28)-N-(Q(55,192)*N*N-65*N),
   'SAFEroster':(Q(5,8)*N-71)*(Q(39,200)*N-2)-N-(Q(12,100)*N*N-30*N),
   'require':Q(25,100)*N*N+18*N-(h+50*H/3+1),'SAFErequire':17*N+1-(50*H/3+1),
   'largeroom':Q(55,192)*N*N-65*N-(Q(25,100)*N*N+18*N),
   'SAFEroom':Q(12,100)*N*N-30*N-(17*N+1+220),
   'neutral':3*(N*N-h-3*N)-(2*N-6+51)*H-(Q(3,4)*N*N-100*N-1000),'nres':9*N-3*H-2}
  bad=[]
  for nm,x in bounds.items():
   pol=sp.Poly(sp.expand(x),z)
   if not all(c>=0 for c in pol.all_coeffs()):bad.append((nm,pol.as_expr()))
   else:total+=1
  assert not bad
  print(rr,mod,'N0',N.subs(z,0),'rem',rem,'identities',len(zeros),'bounds',len(bounds),'bad',bad)
print('passed',total)
