import sympy as sp
z=sp.symbols('z',integer=True,nonnegative=True);Q=sp.Rational;total=0
for mod in range(3):
 k0=(1_000_000-17+63)//64;k0+=(mod-k0)%3;k=k0+3*z;N=64*k+17;D=4*N-3;M=N**3;G=3*N-3
 h=1024*k*k+556*k+75;e=37*k+10;p=27*k+7;m=10*k+3;n=7*k+1;q=111*k+28;g=81*k+20;u=30*k+8;K=21*k+4;v=17*k+4;d0=N-1
 rem=(64*k0+16)%3;B=(N-1-rem)/3;LE=B+rem;c0=u-LE;G0=2*N-2;g0=g-B;q0=G0-g0;Rrep=B+2*rem;L=d0-B
 zeros=[h-(16*N*N+12*N-28)/64,N-5*m-2*n,e-3*m-n,p-2*m-n,q-g-u,g-2*u-K,G-q-g,M-D*h-e-q,D*(N*h+e)-N*M-v,v-m*K+n*u,g-v-d0,(n+2)*u-(m-1)*K-d0,2*q0-G0-c0,g0-2*c0-Rrep-K,q0+L-G0+v,u-(Q(15,32)*N+Q(1,32)),K-(Q(21,64)*N-Q(101,64)),g-(Q(81,64)*N-Q(97,64))]
 assert all(sp.expand(x)==0 for x in zeros)
 H=Q(3,4)*N+10;Hlo=Q(3,4)*N-10
 Fpair=K*(u+3)+4*G0+c0+B+30;Epair=(K+1)*LE+Rrep+6;Ppair=K*(u+3)+Rrep+B+60
 F=6*G0+5*c0+B+10;safe=N-B-6
 bounds={
  'v':v,'vhi':D-v,'d0':d0,'L':L,'npaths':n+2-5,'Qrest':(n-3)*u-K,'Lcap':5*c0-L,'Vcross':v-10,
  'c0lo':c0-(Q(134,1000)*N-25),'c0hi':Q(136,1000)*N+25-c0,'g0lo':g0-(Q(931,1000)*N-60),'g0hi':Q(934,1000)*N+60-g0,'Rrep':N/3+4-Rrep,
  'q0hi':Q(107,100)*N-q0,'c0hip':Q(137,1000)*N-c0,'q0_c0':q0-c0,'q0_G0':G0-q0,
  'A_pair':Q(95,96)*N+52-(2*K+Rrep+12),'A_pair_fit':N-(2*K+Rrep+12),'XP_pair':N-Rrep-12-2*c0,'B_pair':Q(799,1000)*N+60-(B+K+c0+4+1+rem+1),
  'B_pair_fit':N-B-K-c0-4-1-rem-1,'F_pair':Q(156,1000)*N*N+50*N-Fpair,'E_pair':Q(111,1000)*N*N+30*N-Epair,
  'h_pair':h-Fpair,'s0_pair':N*N-h-q0-Epair,'H0_pair':(N-5)*N-Epair-h-q0,'P_pair':Q(156,1000)*N*N+50*N-Ppair,'Hall_pair':h-Ppair-H-3*N,
  'named_pair':(Q(47,100)*N+100-K-3-6-2-1-12-5-3-1)*B-K*c0,'h_j_named':Hlo-Q(47,100)*N-100,
  'offstar':(N-10)*(N-B-6)-5*c0,'Fbound':14*N+10-F,'h_force':h-F,'s0':N*N-h-q0-6,'H0':(N-3)*N-6-h-q0,'Hall':h-B-18-H-N,
  'hlo':h-N*N/4,'hhi':N*N/4+N-h,'H_hi':(H-1)*B-h,'H_lo':h-B*(Hlo+1),'SAFE':safe-(Q(66,100)*N-6),
  'SAFEpair':N-B-c0-4-1-rem-1-Q(39,100)*N,'unusedA':N-10-(H-1)-2,'SAFEown':(Hlo-B)-18,
  'roster':(Q(5,8)*N-71)*(Q(11,24)*N-28)-N-(Q(55,192)*N*N-65*N),
  'SAFEroster':(Q(5,8)*N-71)*(Q(39,200)*N-2)-N-(Q(12,100)*N*N-30*N),
  'require':Q(25,100)*N*N+5*N-(h+10*H/3+1),'SAFErequire':4*N-(10*H/3+1),
  'largeroom':Q(55,192)*N*N-65*N-(Q(25,100)*N*N+5*N),'SAFEroom':Q(12,100)*N*N-30*N-(18+4*N),
  'neutral':3*(N*N-h-3*N)-(2*N-6+11)*H-(Q(3,4)*N*N-100*N-1000),'nres':9*N-3*H-2}
 bad=[]
 for nm,x in bounds.items():
  pol=sp.Poly(sp.expand(x),z)
  if not all(c>=0 for c in pol.all_coeffs()):bad.append((nm,pol.as_expr()))
  else:total+=1
 assert not bad
 print('mod',mod,'N0',N.subs(z,0),'rem',rem,'identities',len(zeros),'bounds',len(bounds),'bad',bad)
print('passed',total)
