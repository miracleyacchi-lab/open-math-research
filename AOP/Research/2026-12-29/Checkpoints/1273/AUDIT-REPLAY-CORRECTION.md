# Immutable replay correction: N18/34/50 actual W2,t15 central upper audit
2027-01-01. Applies to sealed independent audit SHA5d9e4ca2eca0ecf2e228e8bfdebb27c1f7b9e33927bb8512eae808485febda30 and original source SHAedce446bcd2b691f729e4b1b7801ce7dcb8707fec91de22527b944016494dba5 (with source immutable Rrep correction SHA1cdf8e4dd007e4acd33acbe3929b9b49b6b4986a63f9962fa764ba43b0d1fc0b). No original overwritten.

The audit's embedded script accidentally imported `'path':G0-3*g0-2`, a W4 three-edge gate which is **not** an actual required W2 one-edge gate. My preceding actual replay omitted this extra check and produced 438 bounds. Parent replay of original embedded script correctly failed this irrelevant extra check. For ACTUAL W2, each path has ONE edge. Its two physical C0 allocations are q0−c0 and q0 (FIRST/LAST reversed if appropriate), summing exactly G0 (true identity 2q0−G0=c0 already checked). Both positive and each <G0 exactly when q0>c0>0 and q0<G0; q0−c0=g0>0. Every portal outside actual edge star, actual edge raw coordinate rank as mathematical audit. Hence replace only path check by `'path':q0-c0`. All other checks unchanged. Mathematical producer and audit physical proof already use correct one-edge partition (not three-edge). No capacity weakened relative to actual required proof. 
Actual corrected script (SHA256 of exact UTF-8 text without trailing LF 3d7159e6c16e969c8fb74ba74d4633cb473dfc7ce62dc569d906f9594d7bb40c) rerun independently now exit0, output total444 nonnegative polynomial coefficient bounds and 6×16=96 zero identities. Parent independently replayed same replacement and got same result. This correction, script and actual output must accompany original immutable audit.
```python
import sympy as sp
z=sp.symbols('z',integer=True,nonnegative=True);Q=sp.Rational
rows={18:(10,-22,26,25,1,10,157,42,35,9),34:(18,-14,51,48,3,3,93,48,99,51),50:(26,-6,76,71,5,-4,29,22,163,125)}
tot=0
for rr,c in rows.items():
 for parity in (0,1):
  e0,n0,q0a,g0a,u0,K0,v1,v0,d1,d0=c;k0=(10_000_000-rr+63)//64;k0+=(parity-k0)%2;k=k0+2*z;N=64*k+rr;D=4*N-3;G=3*N-3;M=N**3
  h=(16*N*N+12*N-24)/64;e=33*k+e0;p=N-e;m=2*k+2;n=k+n0;q=99*k+q0a;g=93*k+g0a;u=6*k+u0;K=3*k+K0;v=v1*k+v0;delta=d1*k+d0
  Bl=5*k+(1 if parity==0 else 0);Bs=(N-1-3*Bl)/2;B=Bs+Bl;c0=u-Bl;G0=2*N-2;g0=g-B;q0=G0-g0;Rrep=14*Bl-Bs;Sdim=(m-1)*K;Pdim=(n+15)*u
  Ls=N/2;Hs=Ls+1;Ll=Q(3,4)*N+Q(1,2);Hl=Ll+1;hi=h-Bs*Ls-Bl*Ll
  zeros=[M-D*h-(33*N-18)/16,N-31*m-2*n,e-16*m-n,p-15*m-n,q-g-u,g-15*u-K,G-q-g,M-D*h-e-q,D*(N*h+e)-N*M-v,v-m*K+n*u,delta-G+v,Sdim-Pdim-q+delta,2*Bs+3*Bl-N+1,2*q0-G0-c0,g0-15*c0-Rrep-K,q-delta-((N-1) if rr==18 else (0 if rr==34 else -(N-1)))]
  assert all(sp.expand(a)==0 for a in zeros)
  Fpair=K*(u+3)+17*G0+c0+B+30;Epair=(K+1)*Bl+Rrep+18;Ppair=K*(u+3)+Rrep+B+100
  Vem=Q(158,10000)*N;Fa=1216*G0+q0+B+30;Ea=1217+Rrep+N-1;Pa=q+K+Rrep+B+5000
  safePair=N-B-c0-19;safeA=N-B-Vem-1217;safeUpperA=N-B-q0/64-1217
  X=N-1285;safeLow=Q(523,1000)*N-1300;safeHi=Q(524,1000)*N+100
  Safecap=(Q(2615,10000)*N-651)*(N-1300)-(Q(12,1000)*N+60)*(N/2+1300)
  checks={'v':v,'vhi':D-v,'delta':delta,'n':n,'Bl_lo':Bl-Q(78,1000)*N+20,'Bl_hi':Q(79,1000)*N+20-Bl,'Bs_lo':Bs-Q(382,1000)*N+30,'Bs_hi':Q(383,1000)*N+30-Bs,'Bhi':Q(462,1000)*N+30-B,
   'c0lo':c0-Q(15,1000)*N+30,'c0hi':Q(16,1000)*N+30-c0,'Klo':K-Q(46,1000)*N+20,'Khi':Q(47,1000)*N+20-K,
   'Rrep_lo_corrected':Rrep-Q(710,1000)*N+100,'Rrep_hi':Q(712,1000)*N+100-Rrep,'P15':Q(235,1000)*N+100-15*c0,
   'g0lo':g0-Q(992,1000)*N+100,'g0hi':Q(993,1000)*N+100-g0,'q0hi':Q(1009,1000)*N+100-q0,'q0':q0,'path':q0-c0,'q0G0':G0-q0,
   'match5':5*Bl-Bs,'Rrep':Rrep,'hi':hi,'hi_lt':B-hi,'hlo':h-N*N/4,'hhi':N*N/4+N-h,'Sdim':Sdim-Q(1,1000)*N*N,'Pdim':Pdim-Q(1,1000)*N*N,
   'Apair':Q(807,1000)*N+200-(2*K+Rrep+23),'Apairfit':N-2*K-Rrep-23,'Prows':Q(947,1000)*N+250-(15*c0+Rrep+23),'Pfit':N-15*c0-Rrep-23,
   'Bpair':Q(525,1000)*N+100-(B+K+c0+19),'Bfit':N-B-K-c0-19,
   'Fpair':Q(5,1000)*N*N+100*N-Fpair,'Epair':Q(4,1000)*N*N+10*N-Epair,'hpair':h-Fpair,'S0pair':N*N-h-q0-Epair,'H0pair':(N-4)*N-Epair-h-q0,
   'Ppair':Q(5,1000)*N*N+100*N-Ppair,'Hallpair':h-Ppair-Hl-N,
   'namedpair':(Q(6,100)*N+150-K-6-2-14-1-51-10-1)*Bl-K*c0,'namedown':Ll-(Q(6,100)*N+150),
   'SafePairLo':safePair-safeLow,'SafePairHi':safeHi-safePair,'shortoutside':X-2-(Hs-2),'shortreg':X-1-(Hs-1),
   'longoutside':X-2-(Hl-2),'longreg':2*(X-1)-(Hl-1),'otherpairs':(B-2)/2-2,'elevatedSAFE':Q(12,1000)*N+60-(safeHi/2-N/4+6),
   'safeowners':(safeLow-1)/2-82000,'SAFEcap':Safecap-(Q(255,1000)*N*N-2000*N),'SAFEshort':(Q(2615,10000)*N-651)*(N-2600)-(Q(255,1000)*N*N-2000*N),
   'Safereq':Q(25,100)*N*N+600*N-(h+2356*(N/4+1)+1),'safegap':Q(255,1000)*N*N-2000*N-(Q(25,100)*N*N+600*N),
   'neutralS':2*(N*N-h-3*N)-(2*N-6+2357)*Hs-(N*N/2-2000*N-10000),'neutralL':3*(N*N-h-3*N)-(2*N-6+2357)*Hl-(N*N/2-2000*N-10000),'nresS':6*N-3*Hs-1,'nresL':9*N-3*Hl-2}
  if rr==18:
   checks.update({'ASdim':Sdim-q,'APdim':Pdim-delta,'noncentral':m-2-76,'C0alloc':64*K-q0,'Vem':Vem-q0/64-1,'K_Vem':K-Vem,'Balloc':10*K-B,'Blalloc':2*K-Bl,
   'B_A':Q(478,1000)*N+1300-(B+Vem+1217),'rootA':N-B-1217-K-1,'Arows':Q(947,1000)*N+1500-(1297+Rrep+15*c0),'Afit':N-1297-Rrep-15*c0,
   'Fa':2440*N+1000-Fa,'Ea':Q(172,100)*N+1500-Ea,'ha':h-Fa,'S0a':N*N-h-q0-Ea,'H0a':(N-67)*N-Ea-h-q0,'Pa':4*N+5000-Pa,'Ha':h-Pa-Hl-N,
   'namedA':(4000-14-1-3648-10-3)*Bl-q0-(N-1-B)-K,'SafeALo':safeA-safeLow,'SafeAHi':safeHi-safeUpperA})
  if rr==50:
   L=N-1-Bl;Fj=65*G0+64*c0+B+20
   assert sp.expand(q0+L-G0+v-Bs)==0
   checks.update({'d0':N-1,'L':L,'Lcap':64*c0-L,'starfree':v-Bs-128,'vbs':v-Bs-(Q(69,1000)*N-100),'npaths':n+15-64,'Qrest':(n+15-64)*u-K,
   'offstar':(N-69)*(N-B-65)-64*c0,'Fj':133*N+1000-Fj,'hj':h-Fj,'S0j':N*N-h-q0-65,'H0j':(N-3)*N-65-h-q0,'Hallj':h-B-195-Hl-N,'reserveSAFE':N-B-65-safeLow})
  bad=[]
  for nm,x in checks.items():
   pol=sp.Poly(sp.expand(x),z)
   if not all(a>=0 for a in pol.all_coeffs()):bad.append((nm,pol.as_expr()))
   else:tot+=1
  assert not bad
  print(rr,parity,'N0',N.subs(z,0),'identities',len(zeros),'bounds',len(checks),'bad',bad)
print('passed',tot)
```
Actual corrected run exit0:
```
18 0 N0 10000018 identities 16 bounds 84 bad []
18 1 N0 10000082 identities 16 bounds 84 bad []
34 0 N0 10000034 identities 16 bounds 62 bad []
34 1 N0 10000098 identities 16 bounds 62 bad []
50 0 N0 10000050 identities 16 bounds 76 bad []
50 1 N0 10000114 identities 16 bounds 76 bad []
passed 444
```
Thus replay evidence now exact for ACTUAL W2 gate; independent mathematical PASS unchanged and restored verified scalar replay. Scope Nmod64∈{18,34,50},N≥10^7 only. 
