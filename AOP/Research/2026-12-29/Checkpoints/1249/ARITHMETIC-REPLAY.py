import sympy as sp
z=sp.symbols('z',integer=True,nonnegative=True);Q=sp.Rational
rows={23:(2,2,45,17,5,-4,46,20,6,8,185,64,7,2),39:(2,2,45,28,6,-1,80,34,12,10,121,72,71,42),45:(4,1,53,38,10,-3,109,23,17,6,161,111,31,21),61:(4,1,53,51,11,-1,149,31,25,6,97,91,95,89)}
total=0
for rr,data in rows.items():
 for mod in range(3):
  ell,t,a,e0,m0,n0,q0a,g0a,u0,kap0,v1,v0,d1,d0=data;W=ell+1;w0=W+1
  k0=(1_000_000-rr+63)//64;k0+=(mod-k0)%3;k=k0+3*z;N=64*k+rr;D=4*N-3;G=3*N-3;M=N**3
  h=(16*N*N+12*N+9-a)/64;e=a*k+e0;m=(7 if ell==2 else 9)*k+m0;n=(5 if ell==2 else 2)*k+n0
  q=(135 if ell==2 else 159)*k+q0a;g=(57 if ell==2 else 33)*k+g0a;u=(21 if ell==2 else 27)*k+u0;K=(15 if ell==2 else 6)*k+kap0;v=v1*k+v0;delta=d1*k+d0
  rem=(64*k0+rr-1)%w0;B=(N-1-rem)/w0;LE=B+rem;c0=u-LE;g0=g-B;q0=2*N-2-g0;Rrep=(t-1)*B+t*rem
  Sdim=(m-1)*K;Pdim=(n+t)*u
  zeros=[N-e-t*m-n,N-(W*t+1)*m-W*n,e-(ell*t+1)*m-ell*n,q-ell*g-u,g-t*u-K,G-q-g,M-D*h-e-q,D*(N*h+e)-N*M-v,v-m*K+n*u,delta-G+v,Sdim-Pdim-q+delta,g0-t*c0-Rrep-K,W*q0-ell*(2*N-2)-c0,q-delta-(2 if rr in (23,45) else 1)*(N-1)]
  assert all(sp.expand(x)==0 for x in zeros)
  Y=12 if ell==4 else 8;Vcoef=Q(139,1000) if ell==4 else Q(172,1000);Vem=Vcoef*N
  Dloc=38 if ell==4 else 16;vloc=229 if ell==4 else 113;Tloc=190 if ell==4 else 80;Zdon=14 if ell==4 else 8;Aocc=3+Y+Tloc+1+1+Zdon
  X=N-(3+Y+Tloc+1);Safe=N-B-Vem-Tloc-1
  H=Q(3,2)*N+20 if ell==4 else N+20
  lowK=Q(93,1000) if ell==4 else Q(234,1000);hiK=Q(94,1000) if ell==4 else Q(235,1000)
  lowu=Q(421,1000) if ell==4 else Q(328,1000);hiu=Q(423,1000) if ell==4 else Q(329,1000)
  lowc=Q(254,1000) if ell==4 else Q(77,1000);hic=Q(257,1000) if ell==4 else Q(80,1000)
  lowg=Q(347,1000) if ell==4 else Q(640,1000);hig=Q(352,1000) if ell==4 else Q(642,1000)
  loerr=50 if ell==4 else 60;hierr=50 if ell==4 else 80
  SafeLow=Q(690,1000)*N-250 if ell==4 else Q(575,1000)*N-150
  SafeCap=(Q(345,1000)*N-126)*(N-432) if ell==4 else (Q(2875,10000)*N-76)*(N-208)
  F=Tloc*(2*N-2)+q0+B+30;E=Tloc+1+Rrep+(N-1-B)+B
  Ppre=q+K+Rrep+B+1000
  Fpair=K*(u+3)+(9 if ell==4 else 7)*(2*N-2)+c0+B+30
  Epair=(K+1)*LE+Rrep+10;Ppair=K*(u+3)+Rrep+B+100
  bounds={'v':v,'vhi':D-v,'delta':delta,'delta_hi':q-delta,'Sdim':Sdim-q,'Pdim':Pdim-delta,'noncentral':m-2-Dloc,
   'Klo':K-lowK*N+20,'Khi':hiK*N+20-K,'ulo':u-lowu*N+20,'uhi':hiu*N+20-u,
   'clo':c0-lowc*N+30,'chi':hic*N+30-c0,'glo':g0-lowg*N+loerr,'ghi':hig*N+hierr-g0,
   'c0':c0,'q0':q0,'path':2*N-2-ell*g0-2,'q0_hi':2*N-2-q0,
   'C0alloc':(2*K if ell==4 else K)*Y-q0,'Balloc':2*K-B,'Vem':Vem-q0/Y-1,
   'Bocc':N-B-Vem-Tloc-1,'root_capacity':N-B-Tloc-1-K-1,
   'Aocc':N-Aocc-Rrep-t*c0,'force':400*N+1000-F,'excl':2*N+300-E,
   'h':h-F,'s0':N*N-h-q0-E,'H0complete':(N-3-Y)*N-E-h-q0,
   'pre':7*N+1000-Ppre,'Hall':h-Ppre-H-N,
   'named':(1000-(w0+rem-1)-5-1-3*Tloc-10-2)*B-q0-K,
   'X':X-(N-(206 if ell==4 else 92)),'Safe':Safe-SafeLow,
   'hlo':h-N*N/4,'hhi':N*N/4+N-h,'Hhi':(H-1)*B-h,
   'Hlo':h-B*(Q(3,2)*N+Q(3,2) if ell==4 else N+3),
   'otherpairs':(B-2)/2-(25 if ell==4 else 23),
   'safe_slots':(3 if ell==4 else 2)*(SafeLow-1)/2-3000,
   'exceptional':2*(X-(4 if ell==4 else 3))-(H-(4 if ell==4 else 3)),
   'special':(w0-1)*(X-1)-(H-1),
   'Safecap':SafeCap-(Q(286,1000)*N*N-1000*N),
   'Safereq':Q(25,100)*N*N+100*N-(h+(vloc-1)*H/w0+1),
   'safe_gap':Q(286,1000)*N*N-1000*N-(Q(25,100)*N*N+100*N),
   'nres':3*w0*N-3*H-(w0-1),
   'neutral':w0*(N*N-h-3*N)-(2*N-6+vloc)*H-(N*N-1000*N-10000),
   'A_pair':N-(2*K+Rrep+(16 if ell==4 else 13)),
   'XP_pair':N-Rrep-(16 if ell==4 else 13)-t*c0,
   'B_pair':N-B-K-c0-(15 if ell==4 else 11),
   'F_pair':Q(79,1000)*N*N+100*N-Fpair,'E_pair':Q(60,1000)*N*N+100*N-Epair,
   'h_pair':h-Fpair,'s0_pair':N*N-h-q0-Epair,'H0_pair':(N-5)*N-Epair-h-q0,
   'P_pair':Q(79,1000)*N*N+100*N-Ppair,'Hall_pair':h-Ppair-H-(1+rem)*N,
   'Safe_pair':N-B-c0-15-(Q(575,1000)*N-100),
   'Safe_pair_cap':(Q(2875,10000)*N-51)*(N-60)-(Q(286,1000)*N*N-1000*N),
   'named_pair':(Q(32,100)*N+150-K-6-6-2-1-3*(9 if ell==4 else 7)-5-5-1)*B-K*c0,
   'named_h':(N-20)-(Q(32,100)*N+150)}
  bad=[]
  for nm,expr in bounds.items():
   poly=sp.Poly(sp.expand(expr),z)
   if not all(c>=0 for c in poly.all_coeffs()):bad.append((nm,poly.as_expr()))
   else:total+=1
  assert not bad
  print(rr,mod,'N0',N.subs(z,0),'rem',rem,'identities',len(zeros),'bounds',len(bounds),'bad',bad)
print('passed',total)
