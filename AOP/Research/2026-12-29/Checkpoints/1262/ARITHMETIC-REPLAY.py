import sympy as sp
z=sp.symbols('z',integer=True,nonnegative=True);Q=sp.Rational
rows={14:(11,2,-3,30,9,3,0,45,9,147,30),46:(36,6,-8,103,32,7,11,173,122,19,13),62:(48,6,-4,140,43,11,10,109,104,83,79)}
tot=0
for rr,c in rows.items():
 e0,m0,n0,q0a,g0a,u0,K0,v1,v0,d1,d0=c;k0=(1_000_000-rr+63)//64;k=k0+z;N=64*k+rr;D=4*N-3;G=3*N-3;M=N**3
 h=(16*N*N+12*N-40)/64;e=49*k+e0;p=N-e;m=4*k+m0;n=3*k+n0;q=147*k+q0a;g=45*k+g0a;u=12*k+u0;K=9*k+K0;v=v1*k+v0;delta=d1*k+d0
 Bl=8*k+1;Bs=6*k+(rr-6)//4;B=Bl+Bs;c0=u-Bl;G0=2*N-2;g0=g-B;q0=G0-g0;Rrep=2*Bl-Bs;Ls=N+1;Hs=Ls+1;Ll=Q(5,4)*N+Q(3,2);Hl=Ll+1
 Sdim=(m-1)*K;Pdim=(n+3)*u;hi=h-Bs*Ls-Bl*Ll
 zeros=[p-3*m-n,N-13*m-4*n,e-10*m-3*n,q-3*g-u,g-3*u-K,G-q-g,M-D*h-e-q,D*(N*h+e)-N*M-v,v-m*K+n*u,delta-G+v,Sdim-Pdim-q+delta,5*Bl+4*Bs-N+1,g0-3*c0-Rrep-K,4*q0-3*G0-c0,q-delta-(0 if rr==14 else (2 if rr==46 else 1)*(N-1))]
 assert all(sp.expand(a)==0 for a in zeros)
 Fpair=K*(u+3)+13*G0+c0+B+30;Epair=(K+1)*Bl+Rrep+14;Ppair=K*(u+3)+Rrep+B+100
 Vem=Q(77,1000)*N;Fa=270*G0+q0+B+20;Ea=271+Rrep+N-1;Pa=q+K+Rrep+B+2000;safe=N-B-Vem-271
 checks={'v':v,'vhi':D-v,'delta':delta,'delta_hi':q-delta,'Sdim':Sdim-q,'Pdim':Pdim-delta,'noncentral':m-2-27,
 'Klo':K-Q(140,1000)*N+20,'Khi':Q(141,1000)*N+20-K,'ulo':u-Q(187,1000)*N+20,'uhi':Q(188,1000)*N+20-u,'Bl_lo':Bl-Q(124,1000)*N+20,'Bl_hi':Q(126,1000)*N+20-Bl,'Bhi':Q(219,1000)*N+20-B,
 'c0lo':c0-Q(62,1000)*N+25,'c0hi':Q(63,1000)*N+25-c0,'rep':Q(157,1000)*N+30-Rrep,'glo':g0-Q(484,1000)*N+50,'ghi':Q(485,1000)*N+50-g0,'q0hi':Q(1516,1000)*N+60-q0,'q0':q0,'path':G0-3*g0-2,'q0_G0':G0-q0,
 'assignC':20*K-q0,'assignE':2*K-B,'assignLONG':K-Bl,'Vem':Vem-q0/20-1,'match':Bl-Bs-2,'hi':hi,'hi_lt':B-hi,'hlo':h-N*N/4,'hhi':N*N/4+N-h,
 'Apair':Q(439,1000)*N+100-(2*K+Rrep+19),'Apair_fit':N-2*K-Rrep-19,'Prows':N-Rrep-19-3*c0,'Bpair':Q(424,1000)*N+100-(B+K+c0+15),'Bfit':N-B-K-c0-15,
 'Fpair':Q(28,1000)*N*N+100*N-Fpair,'Epair':Q(19,1000)*N*N+100*N-Epair,'Hpair':h-Fpair,'S0pair':N*N-h-q0-Epair,'H0pair':(N-4)*N-Epair-h-q0,'Ppair':Q(28,1000)*N*N+100*N-Ppair,'Hallpair':h-Ppair-Hl-N,
 'namedpair':(Q(215,1000)*N+150-K-6-2-2-1-39-5-1)*Bl-K*c0,'named_own':Ll-(Q(215,1000)*N+150),'safepair':N-B-c0-15-(Q(715,1000)*N-100),
 'pair_roles':(Q(73,1000)*N+99)*Bl-K*c0,'pair_slots':N-B-c0-16-(Q(73,1000)*N+100),
 'pairSAFE':(Q(3575,10000)*N-51)*(Q(75,100)*N-100)-(Q(267,1000)*N*N-1000*N),
 'pair_require':Q(25,100)*N*N+6*N-(h+16*(N/4+1)+1),'pair_gap':Q(267,1000)*N*N-1000*N-(Q(25,100)*N*N+6*N),
 'B_A':Q(296,1000)*N+320-(B+Vem+271),'Arootfit':N-B-271-K-1,'Arows':Q(346,1000)*N+400-(302+Rrep+3*c0),'Arowfit':N-302-Rrep-3*c0,
 'Fa':550*N+1000-Fa,'Ea':Q(116,100)*N+400-Ea,'ha':h-Fa,'s0a':N*N-h-q0-Ea,'H0a':(N-23)*N-Ea-h-q0,'Pa':4*N+2000-Pa,'Ha':h-Pa-Hl-N,
 'namedA':(1000-2-1-810-10-3)*Bl-q0-(N-1-B)-K,'SafeA':safe-(Q(704,1000)*N-292),'SafeAlow':safe-(Q(70,100)*N-400),'Safe_slotsA':safe-1-7000,
 'SAFEa':(Q(350,1000)*N-201)*(Q(75,100)*N-650)-(Q(261,1000)*N*N-1000*N),
 'Areq':Q(25,100)*N*N+100*N-(h+351*(N/4+1)+1),'Agap':Q(261,1000)*N*N-1000*N-(Q(25,100)*N*N+100*N),
 'exceptional':2*(N-294-3)-(Hs-3),'specialS':3*(N-294-1)-(Hs-1),'specialL':4*(N-294-1)-(Hl-1),
 'longoutside':2*(N-294-3)-(Hl-3),'otherpairs':(B-1)/2-1-5,
 'neutralS':4*(N*N-h-3*N)-(2*N-6+352)*Hs-(N*N-1000*N-10000),
 'neutralL':5*(N*N-h-3*N)-(2*N-6+352)*Hl-(N*N-1000*N-10000)}
 bad=[]
 for nm,x in checks.items():
  pol=sp.Poly(sp.expand(x),z)
  if not all(a>=0 for a in pol.all_coeffs()):bad.append((nm,pol.as_expr()))
  else:tot+=1
 assert not bad
 print(rr,'N0',N.subs(z,0),'identities',len(zeros),'bounds',len(checks),'bad',bad)
print('passed',tot)
