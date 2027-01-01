# General order4 polynomial exact LINEAR-room generator for ALL fixed ell,t,kappa (including gcd(T,kappa)>1)
2027-01-01. Independent mathematical audit required. Generalizes new fixed ell2,t2,kappa15 polynomial source SHAa7aee2e399aa1d24ec78482f0f4d0efc58a12f1543f2cb84efabf41fdc4d8d39 and CP1070 sublinear order4 result, without repeating their modular cases. Consumes CP1064 bounded leftover components (root accepted conditional actual math), order4 bounded-component uniform physical capacity proof SHA83faad8fc8cfb523892829416ba0c8d751d494ac15c2bf0343d562f45be48c97, accepted actual variable-E CP0961 one-copy geometry and CP1016 whole-point both-sign transfer. No primality, elliptic curve, Burgess interval input or GF rank computations needed. All actual factors grow, arbitrary fixed ell≥1,t≥2,kappa≥2; notably NO coprimality restriction between kappa and T=(ell+1)t+1. Conditional on independently accepted actual capacity consumer, not arbitrary prescribed format/whole AOP/H3/Lean claim.

## 1. Arbitrary parameters and slope choice
Fix any integers ell≥1,t≥2,kappa≥2. Write T=(ell+1)t+1, Acoef=ell*t+1, so (ell+1)Acoef−ell T=1. Let a target real slope triple x,y,z>0, x+y+z=T, in any open strict physical capacity box allowed by the order4 uniform theorem (in particular the usual center x=ell*t−3/4,y=t+3/2,z=1/4). Fix any desired 0<|Delta|<T integer. Will produce infinitely many exact true critical physical formats (d,a,b,c) with n/u and |room|/u positive limits, both arbitrarily small n/u and any prescribed ratio |room|/n→|Delta|/T. 
Set b0=T kappa+1, choose j=b0^e for e≥1 large, J0=kappa j. Choose L=b0^f, f≥e, sufficiently large after fixed j, and P0=L²/j integer. Thus gcd(b0,T kappa)=1 and j,L≡1 mod T kappa. Define an integer mu in class Acoef mod T nearest to J0 x/T+y/T (error ≤T/2). Choose integer A in the single CRT class A≡0 mod T and A≡1 mod b0 nearest to L(mu−y/T)/J0 (error ≤T b0/2). Define B=mu L−J0 A, C=L−A−B=(J0−1)A−(mu−1)L. Since mu class is fixed modT (no restriction modkappa needed!), B≡Acoef modT, B divisible j. For each prime dividing b0, C≡−A≡−1, hence gcd(C,L P0)=1 exactly, regardless of kappa,T sharing factors.
Slope approximation proof: write gamma=mu−(J0 x/T+y/T), |gamma|≤T/2, and E=A−L(mu−y/T)/J0, |E|≤T b0/2. Then
   A/L = x/T + gamma/J0 + E/L,
   B/L = y/T − J0 E/L,
   C/L = z/T − gamma/J0 + (J0−1)E/L.
After taking e large, then f sufficiently large, all A,B,C positive and limiting slopes (T A/L,T B/L,T C/L) in any desired strict neighborhood of (x,y,z). In particular for tolerance eta>0, sufficient to ensure T²/(2J0)<eta/4 and T² b0 J0/(2L)<eta/4; then each slope deviation <eta/2. This uses no density-of-residues assumption: mu nearest in AP of step T, A nearest in AP of step T b0 (CRT); the relative errors explicitly go to zero in correct order.

## 2. Exact AP core/rank / signed room identities
Put z0=L(3−Delta)+J0−1. Choose k in the one arithmetic progression specified by
   C k + z0≡0 mod L P0,  k≡Delta+(ell+1)kappa modT .
Exists since C unit modulo first modulus and gcd(L P0,T)=1; period T L P0. All underlying variables integers, k positive and sufficiently large. Mod L the first congruence implies (J0−1)(Ak+1)≡0. Since j multiple b0, J0−1 coprime L. Hence Ak≡−1 modL and Bk≡−J0 Ak≡J0 modL. Define integer actual core dimensions
   a=(Ak+1)/L, b=(Bk−J0)/L, c=(Ck+z0)/L.
They sum to k+3−Delta and all grow positively with k. Also c divisible P0. Define
   G=k−Delta=a+b+c−3, N0=T kappa c/P0, n=N0−kappa,
   u=(G−(ell+1)kappa)/T, D=N0 k/kappa,
   v=(D−(ell+1)N0)/T, m=v−u,
   sigma=Delta N0/T.
All integers: N0 divisible T kappa, k modT fixed, D multiple T. For large k u,n positive linear, m positive quadratic. Then kappa m−n u=kappa v−N0 u=(kappa D−N0 G)/T=sigma exactly. No need gcd(T,kappa)=1.
The crucial rational factor trick (do not falsely assert integral P0/kappa when kappa and b0 coprime): put P=P0/kappa=L²/J0 (a positive rational). Compute
   Pab+1=[(Ak+1)(Bk−J0)+J0]/J0
        = k(ABk−J0 A+B)/J0
        = k H'/kappa,
where H'=(ABk−J0 A+B)/j integer since j|B,J0. ModT, using j≡1,A≡0,B≡Acoef, H'≡Acoef exactly. Thus h=(H'−Acoef)/T is integral and positive for large k. This is where NONCOPRIME kappa works: the potentially noninteger polynomial quotient H'/kappa is multiplied by kappa in true rank expression. No cancellation assumption mod T.
For M=abc, N0=T c/P, so
   TM+N0=N0(Pab+1)=D H'=D(Th+Acoef).
Define p=t m+n,d=(ell+1)p+m=T m+(ell+1)n,e=ell p+m=Acoef m+ell n,g=t u+kappa,q=ell g+u=Acoef u+ell kappa. Then d+G=D and q+g=G, and T(e+q)=Acoef D−N0 using Acoef(ell+1)−ell T=1. Consequently M=Dh+e+q exact. Original rank r=dh+e. For large k 0<e<d,0<q<G, so h literal floor(r/d). Room:
   dM−rD=dq−eG=p u−m g=−(m kappa−n u)=−sigma.
And 1≤|sigma|≤n<D eventually since |Delta|≤T−1, n=N0−kappa, N0 large, D/N0=k/kappa grows. This is true upper critical r=ceil(dM/D) for sigma>0; lower critical r=floor(dM/D) for sigma<0. Adjacent side requires genuine whole point transfer CP1016/CP1064, not arithmetic alone.

For each fixed e,f (stated quantifier) and Delta, k→∞ along AP, u~k/T, actual a/u→T A/L, b/u→T B/L, c/u→T C/L all positive, d~(n/u)(T/kappa)u². Also
   n/u→T² kappa C/(L P0)>0,
   |sigma|/n→|Delta|/T .
Thus genuine room and n BOTH Θ(u) for every individual fixed ray, all four dimensions grow. By increasing f after e fixed, n/u limit can be made arbitrarily small while keeping slopes in any strictly chosen open box; for example if c/u limiting slope ≤c_+, then T² kappa C/(L P0)≤T kappa c_+/P0, so choose P0>2T kappa c_+/epsilon for any specified epsilon>0. This positive constant is not uniformly bounded below across all f. No fixed room or near-u^(1/3) restriction. Varied Delta gives all rational fractions ±|Delta|/T, and varying arbitrary ell,t makes fractions dense in (−1,1). However |room|/D=|Delta|kappa/(T k)→0 on each ray: this does NOT cover room comparable to expected tangent dimension D, general n<s or arbitrary fixed formats. All ranks for the constructed actual formats only.

## 3. Consume actual uniform order4 CP1064 capacity, arbitrary ell,t,kappa
Take the usual strict physical slopes x=ell*t−3/4,y=t+3/2,z=1/4 and closed coordinate box radius eta=1/100 (actual sum fixed). Choose w=max(4,ell+2) and lambda=1/3, Gmax=T. Entire box gives a_- >0 for ell≥1,t≥2; CORE c0/u→1−beta z, beta=(w−ell−1)/w∈(0,1), t c0/u≥t(1−.26)>1; g0/u→t−z/w>0, q0 positive and G0−ell g0 slope ≥T−.26−ell(t−.24/w)>0. MAIN safe B/u≥y_-−t+z_-/w>1/3, LEFTOVER safe B/u≥y_-−t−1+(beta+1/w)z_->1/3. These are strict path, dense and safe capacity conditions, uniform n independent. E width partition has Bcount=floor((c−1)/w), w..2w−1, genuine c0,LE, g0 path branches as prior. In particular for all sufficiently large u exact integer bounds used in SHA83faad8f... hold with these chosen constants. No Hamming or fused factor invoked. 
For explicit epsilon and N form all constants precisely as in that prior order4 uniform capacity note: d_-=T/(2kappa), d_+=T(2/kappa+1)+(ell+1)(1+kappa), H_-=a_- b_- c_-/(2d_+), H_+=a_+ b_+ c_+/d_-, B_-=c_-/(2w), B_+=2c_+/w, J_-=H_-/B_+, J_+=H_+/B_-+1. Then h between H_-u²/n and H_+u²/n, integer balanced h_j between J_-u/n−1 and J_+u/n. **Bounded h_j** at fixed linear ratio is deliberately allowed and explicitly covered by the epsilon minimum.
Let Cmax=4kappa−1, Pmax=Cmax(t+1), Tmax=Cmax+ell Pmax, Vmax=Cmax+(ell+1)Pmax. For ordinary role minima one may take fixed K_B=ceil((b_++3)/B_-), Kbridge=ceil(10/B_-) (bridge/first adequate strict slopes). Define wmax=2w−1, bstar_max=wmax−ell−1, repair_max=t bstar_max−1, Fmax=ceil(1/B_-)+1, M_role=Kbridge+max(K_B,repair_max+bstar_max+Fmax,repair_max+kappa), Lmaxgrp=max(1,repair_max+bstar_max), P_pre=B_+(1+Kbridge+max(K_B,repair_max))+kappa+3, F_force=Tmax Gmax+3+B_++(K_B+Kbridge)B_++2. These are EXACT conservative local true role and capacity constants of order4 CP1064 note (not estimated independently assigned row coefficients).
Choose
   epsilon=(1/2)*min{1/2,J_-/(M_role+3),H_-/[2(P_pre+J_++a_+ Lmaxgrp+1)],H_-/[2 F_force]},
and N=1+ceil(max{4H_+/(a_- b_-),4J_+/min(a_-,b_-,lambda),256H_+/(a_- lambda),(Gmax J_++wmax H_+)/(w a_- b_-/4)}).
All positive finite since all fixed ell,t,kappa and slopes. Then choose large e,f as §1–2 to get n/u limit ∈(0,epsilon/2). Eventually exact N≤n≤epsilon u. E h_j≥J_-/epsilon−1≥M_role+2 covers DISTINCT actual roles, ≥2 matched sites for special sums, not assuming h_j→∞. Forced actual C0 stars/support/special/filler count≤F_force u, h−P_pre u−max h_j≥a_+ Lmaxgrp u, so old exact physical total and per-group Hall match and C0 complete s0. h≤H_+u²/N provides room for genuine E auxiliary fibers in unused safe 2×2 tiles, whose disjoint reserved rows/cols and other-slot pure representatives consume only O(u) loss because vloc bounded; h_j≤J_+u/N ensures actual own coordinate matching and support pair fits. Exact reserve-row neutral n_row=w_j(b−1)−(h_j−1)≥0 and s_j=w_j ab−(G0−1)h_j−w_j h−(w_j−1) enough after vloc h_j,n_row by last N clause. All other safe filler and complement roles from original order4 proof. Bounded components CP1064 replace huge n-wide local stars by true ≤Cmax objects and finite actual local rank opens on SAME global original labels; common radial p_* across all components upper, SAME F0 new whole point lower retained. Since |sigma|≤n≪m (u large), enough reserved donors/targets, c0≫Cmax(2kappa−1)+1, at least one actual MAIN original label. No lower global F-index distinctness claimed across disjoint d slots. Thus both true critical sides and all ranks follow by accepted geometry after independent audit of this application, for every sufficiently large k in each AP.
This yields genuinely arbitrary fixed packet integer parameters even kappa multiple of T. One can diagonalize over a sequence of unbounded ell,t,kappa by choosing e,f,k successively large; no uniform k-threshold across varying triples nor uniform positive n/u across such sequence asserted. Not claiming t=1, kappa=1, ell=0 via this specific capacity proof. No nonnearperfect room comparable to D, no arbitrary prescribed formats. 

## 4. Exact reproducible arithmetic regression
Embedded script selects 6 different triples, including gcd(kappa,T)=T (2,2,7),(3,3,13),(5,4,25), and gcd=4 (2,5,12); both signs, Delta=±1 and ±(T−1), two AP terms each. Verifies exact Fraction box and capacity-constant inequalities, 48/48 exact polynomial identities, room true floor/ceil, positivity/n<D/roles bound prerequisites. No tensor computation and not claiming specific finite terms have passed all actual local integer geometry gates (the theorem gives eventual k). 

Code SHA256 6777c8e6e92c8f9015c87c62c68d6ae1d5ab655d8951ef4b09d1ba40b6a64eb5
Raw stdout SHA256 cef978024bfeac98e65e8d64d1456a7cf77b42773745772c568cf21a1e919ff2
--- BEGIN EXACT verify_general_order4_linear.py ---
from fractions import Fraction as F
from math import gcd,ceil

def nearest(residue,modulus,target):
    y=(target-residue)/modulus+F(1,2)
    return residue+modulus*(y.numerator//y.denominator)

def constants(ell,t,kappa):
    T=(ell+1)*t+1; w=max(4,ell+2)
    x,y,z=F(ell*t)-F(3,4),F(t)+F(3,2),F(1,4)
    epsbox=F(1,100)
    am,ap,bm,bp,cm,cp=x-epsbox,x+epsbox,y-epsbox,y+epsbox,z-epsbox,z+epsbox
    Gmax=T; lam=F(1,3)
    dmin=F(T,2*kappa);dmax=T*(F(2,kappa)+1)+(ell+1)*(1+kappa)
    Hm=am*bm*cm/(2*dmax);Hp=ap*bp*cp/dmin
    Bm=cm/(2*w);Bp=2*cp/w
    Jm=Hm/Bp;Jp=Hp/Bm+1
    Cmax=4*kappa-1;Pmax=Cmax*(t+1);Tmax=Cmax+ell*Pmax
    KB=ceil((bp+3)/Bm);Kbridge=ceil(F(10)/Bm)
    bstar=2*w-ell-2; repair=t*bstar-1
    Fmax=ceil(1/Bm)+1;Mrole=Kbridge+max(KB,repair+bstar+Fmax,repair+kappa)
    Lmaxgrp=max(1,repair+bstar)
    Ppre=Bp*(1+Kbridge+max(KB,repair))+kappa+3
    Fforce=Tmax*Gmax+3+Bp+(KB+Kbridge)*Bp+2
    eps=min(F(1,2), Jm/(Mrole+3), Hm/(2*(Ppre+Jp+ap*Lmaxgrp+1)), Hm/(2*Fforce))/2
    N=ceil(max(4*Hp/(am*bm),4*Jp/min(am,bm,lam),256*Hp/(am*lam), (Gmax*Jp+(2*w-1)*Hp)/(w*am*bm/4)))+1
    beta=F(w-ell-1,w)
    assert all((KB*Bm>bp+2, Kbridge*Bm/3>2, F(2,3)*Kbridge*Bm>6,
        am>0, bm-t+cm/w>lam,bm-t-1+(beta+F(1,w))*cm>lam,
        T-cp-ell*(t-cm/w)>0,t*(1-beta*cp)>1,ap+bp<Gmax,
        Hp/N<am*bm/4,Jp/N<min(am,bm,lam)/4,Hp/N<am*lam/256,
        (Gmax*Jp+(2*w-1)*Hp)/N<w*am*bm/4))
    return x,y,z,epsbox,eps,N,w

def run(ell,t,kappa):
    T=(ell+1)*t+1;Acoef=ell*t+1
    x,y,z,eta,eps,N,w=constants(ell,t,kappa)
    b0=T*kappa+1
    j=b0
    while F(T*T,2*kappa*j)>=eta/4: j*=b0
    J0=kappa*j
    mu=nearest(Acoef,T,F(J0)*x/T+y/T)
    L=j
    while F(T*T*b0*J0,2*L)>=eta/4 or F(2*T*kappa)*(z+eta)/(L*L//j)>=eps:
        L*=b0
    P0=L*L//j
    A=nearest(1+b0*(T-1),T*b0,L*(F(mu)-y/T)/J0)
    B=mu*L-J0*A; C=L-A-B
    assert A%T==0 and A%b0==1 and mu%T==Acoef and j%T==L%T==1%T
    assert B%j==0 and B%T==Acoef%T and gcd(C,L*P0)==1 and min(A,B,C)>0
    slopes=tuple(F(T*v,L) for v in (A,B,C))
    assert all(abs(v-f)<eta/2 for v,f in zip(slopes,(x,y,z)))
    rate=F(T*T*kappa*C,L*P0)
    assert 0<rate<eps/2
    print("base",ell,t,kappa,"T",T,"gcd",gcd(T,kappa),"j",j,"L",L,"mu",mu,"A,B,C",(A,B,C),"eps",eps,"N",N,"rate",rate,"slopes",*(str(v) for v in slopes))
    for delta in sorted({1,-1,T-1,1-T}):
      z0=L*(3-delta)+J0-1
      mod0=L*P0;k0=(-z0*pow(C,-1,mod0))%mod0
      k0+=mod0*((delta+(ell+1)*kappa-k0)*pow(mod0,-1,T)%T)
      mod=T*mod0
      for K in (1,2):
        k=k0+K*mod
        a=(A*k+1)//L;b=(B*k-J0)//L;c=(C*k+z0)//L
        N0=T*kappa*c//P0;G=k-delta;u=(G-(ell+1)*kappa)//T
        D=N0*k//kappa;v=(D-(ell+1)*N0)//T
        m=v-u;n=N0-kappa;sigma=delta*N0//T
        HH=(A*B*k-J0*A+B)//j;h=(HH-Acoef)//T
        p=t*m+n;d=(ell+1)*p+m;e=ell*p+m;g=t*u+kappa;q=ell*g+u
        M=a*b*c;r=d*h+e
        assert ((A*k+1)%L,(B*k-J0)%L,(C*k+z0)%L,c%P0,N0%(T*kappa),(G-(ell+1)*kappa)%T,(A*B*k-J0*A+B)%j,(HH-Acoef)%T)==(0,)*8
        assert T*M+N0==D*HH and T*(e+q)==Acoef*D-N0
        assert G==a+b+c-3==g+q and M==D*h+e+q and D==d+G and m*kappa==n*u+sigma and d*M-r*D==-sigma
        assert 1<=abs(sigma)<=n<D and 0<e<d and 0<q<G and min(d,a,b,c,r,h,m,u,n)>0
        assert r==((d*M+D-1)//D if sigma>0 else d*M//D)
        assert all(abs(F(v,u)-f)<eta for v,f in zip((a,b,c),(x,y,z))) and N<=n<=eps*u
        E=(c-1)//w; hlo,rem=divmod(h,E)
        print("case",ell,t,kappa,delta,K,"k",k,"room",-sigma,"n",n,"u",u,"d",d,"h_j",hlo,hlo+(rem>0))

triples=((1,2,2),(2,2,7),(3,3,13),(4,2,5),(5,4,25),(2,5,12))
for args in triples: run(*args)
print("PASS",len(triples)*8,"exact arithmetic cases; no tensor computation")
--- END EXACT verify_general_order4_linear.py ---
--- BEGIN EXACT RAW LOG ---
base 1 2 2 T 5 gcd 1 j 14641 L 2357947691 mu 7323 A,B,C (589631890, 1649938213, 118377588) eps 32457/867040000 N 571 rate 5918879400/895430243255237372246531 slopes 2948159450/2357947691 563465/161051 591887940/2357947691
case 1 2 2 -4 1 k 4833151354027597032330095 room 5111614704 n 6389518378 u 966630270805519406466019 d 15440754700107457778625701082492951 h_j 1058845441309400 1058845441309401
case 1 2 2 -4 2 k 9310302570303783893562750 room 9846718224 n 12308397778 u 1862060514060756778712550 d 57297453734417391230259970301784746 h_j 1058845441309400 1058845441309401
case 1 2 2 -1 1 k 5365297079120438136291438 room 1418605038 n 7093025188 u 1073059415824087627258287 d 19028093661652048293155473321370171 h_j 1058845441309400 1058845441309401
case 1 2 2 -1 2 k 9842448295396624997524093 room 2602380918 n 13011904588 u 1968489659079324999504818 d 64034499066012062042499617173619341 h_j 1058845441309400 1058845441309401
case 1 2 2 1 1 k 7212444634607727826009885 room -1906997906 n 9534989528 u 1442488926921545565201976 d 34385292031132235604439229749742141 h_j 1058845441309400 1058845441309401
case 1 2 2 1 2 k 11689595850883914687242540 room -3090773786 n 15453868928 u 2337919170176782937448507 d 90324741050426325260090163452898561 h_j 1058845441309400 1058845441309401
case 1 2 2 4 1 k 7744590359700568929971228 room -8190797072 n 10238496338 u 1548918071940113785994244 d 39646480018552188883013498161681536 h_j 1058845441309400 1058845441309401
case 1 2 2 4 2 k 12221741575976755791203883 room -12925900592 n 16157375738 u 2444348315195351158240775 d 98735635407896358836374306497795331 h_j 1058845441309400 1058845441309401
base 2 2 7 T 7 gcd 7 j 2500 L 15625000000 mu 8125 A,B,C (7254017701, 7815232500, 555749799) eps 28269/3849340000 N 2394 rate 190622181057/1525878906250000000000000000 slopes 50778123907/15625000000 21882651/6250000 3890248593/15625000000
case 2 2 7 -6 1 k 14760300074788965139598727699 room 225789489702 n 263421071312 u 2108614296398423591371246812 d 555453436941071845626988354894678381578 h_j 364320129788364417 364320129788364418
case 2 2 7 -6 2 k 25441452418538965139598727699 room 389179930608 n 454043252369 u 3634493202648423591371246812 d 1650217114443513251876988348004052524127 h_j 364320129788364417 364320129788364418
case 2 2 7 -1 1 k 16796103797617886936473727699 room 42821890321 n 299753232240 u 2399443399659698133781961097 d 719240914624928631663838775088123973679 h_j 364320129788364417 364320129788364418
case 2 2 7 -1 2 k 27477256141367886936473727699 room 70053630472 n 490375413297 u 3925322305909698133781961097 d 1924881548084401287913838772025623116228 h_j 364320129788364417 364320129788364418
case 2 2 7 1 1 k 11201733880499455655223727699 room -28558969712 n 199912787977 u 1600247697214207950746246811 d 319909978603866447609522098284252724990 h_j 364320129788364417 364320129788364418
case 2 2 7 1 2 k 21882886224249455655223727699 room -55790709863 n 390534969034 u 3126126603464207950746246811 d 1220861756280258049172022096753001867539 h_j 364320129788364417 364320129788364418
case 2 2 7 6 1 k 13237537603328377452098727699 room -202495670496 n 236244948905 u 1891076800475482493156961096 d 446757342103761241301088287180823317091 h_j 364320129788364417 364320129788364418
case 2 2 7 6 2 k 23918689947078377452098727699 room -365886111402 n 426867129962 u 3416955706725482493156961096 d 1458586075737184092863588289477697459640 h_j 364320129788364417 364320129788364418
base 3 3 13 T 13 gcd 13 j 28900 L 24137569000000 mu 238430 A,B,C (15318371630211, 8355199727300, 463997642489) eps 46247/25737571000 N 9699 rate 1019402820548333/486611918756668684810000000000000000 slopes 199138831192743/24137569000000 3758394341/835210000 6031969352357/24137569000000
case 3 3 13 -12 1 k 7413950214322007199407156912345537109 room 1102826759861268 n 1194728989849694 u 570303862640154399954396685565041313 d 681358557719450307323581350964923842644313969945730 h_j 88608625746716468191588 88608625746716468191589
case 3 3 13 -12 2 k 13739905158158700101937156912345537109 room 2043813978828960 n 2214131810398027 u 1056915781396823084764396685565041313 d 2340150852502393242641210358927644321455576491452599 h_j 88608625746716468191588 88608625746716468191589
case 3 3 13 -1 1 k 8445625775927426856723530517276537109 room 104690727617268 n 1360979459024471 u 649663521225186681286425424405887466 d 884178707664987502699106241429530241791424474661102 h_j 88608625746716468191588 88608625746716468191589
case 3 3 13 -1 2 k 14771580719764119759253530517276537109 room 183106329197909 n 2380382279572804 u 1136275439981855366096425424405887466 d 2704769922046599712120355166622325505474427767167971 h_j 88608625746716468191588 88608625746716468191589
case 3 3 13 1 1 k 10933550403069027849882871172718537109 room -135530673215470 n 1761898751801097 u 841042338697617526914067013286041312 d 1481831446763207781749248862997254942672734829339122 h_j 88608625746716468191588 88608625746716468191589
case 3 3 13 1 2 k 17259505346905720752412871172718537109 room -213946274796111 n 2781301572349430 u 1327654257454286211724067013286041312 d 3692606873794021185988323645248552334514236443845991 h_j 88608625746716468191588 88608625746716468191589
case 3 3 13 12 1 k 11965225964674447507199244777649537109 room -1779830050131588 n 1928149220975874 u 920401997282649808246095752126887465 d 1774672394045179725999067691481121862171028412054494 h_j 88608625746716468191588 88608625746716468191589
case 3 3 13 12 2 k 18291180908511140409729244777649537109 room -2720817269099280 n 2947552041524207 u 1407013916039318493056095752126887465 d 4147246740674662404341762390962494038884270797561363 h_j 88608625746716468191588 88608625746716468191589
base 4 2 5 T 11 gcd 1 j 175616 L 1727094849536 mu 578730 A,B,C (1138302947881, 549796620800, 38995280855) eps 568521/95124577000 N 3627 rate 23592144917275/29334891491018187280695810850816 slopes 12521332426691/1727094849536 34437425/9834496 428948089405/1727094849536
case 4 2 5 -10 1 k 481238129632496239564468592629223 room 31985828256600 n 35184411082255 u 43748920875681476324042599329928 d 3386416036289053800342340429006703345873947563 h_j 86091157590393575697 86091157590393575698
case 4 2 5 -10 2 k 803921936033696299652122511988199 room 53433232726850 n 58776555999530 u 73083812366699663604738410180744 d 9450352538507025026711984416779710456401909284 h_j 86091157590393575697 86091157590393575698
case 4 2 5 -1 1 k 520145362020769365093179537544679 room 3457182461990 n 38029007081885 u 47285942001888124099379957958605 d 3956122331179495059916955949239673387119807982 h_j 86091157590393575697 86091157590393575698
case 4 2 5 -1 2 k 842829168421969425180833456903655 room 5601922909015 n 61621151999160 u 76620833492906311380075768809421 d 10387220859331160317389262323478734801352185959 h_j 86091157590393575697 86091157590393575698
case 4 2 5 1 1 k 564645169929407844109299071899111 room -3752953541955 n 41282488961500 u 51331379084491622191754461081735 d 4661991598955014211734730347035448939832645301 h_j 86091157590393575697 86091157590393575698
case 4 2 5 1 2 k 887328976330607904196952991258087 room -5897693988980 n 64874633878775 u 80666270575509809472450271932551 d 11513028493895279125321289207359593459979280686 h_j 86091157590393575697 86091157590393575698
case 4 2 5 10 1 k 603552402317680969638010016814567 room -40115531782850 n 44127084961130 u 54868400210698269967091819710412 d 5326601627113284654402125590599675578722556152 h_j 86091157590393575697 86091157590393575698
case 4 2 5 10 2 k 926236208718881029725663936173543 room -61562936253100 n 67719229878405 u 84203291701716457247787630561228 d 12544800547987243599091346837389874402573607793 h_j 86091157590393575697 86091157590393575698
base 5 4 25 T 25 gcd 25 j 391876 L 60179143072269376 mu 7543621 A,B,C (46337987955632675, 13239438028742996, 601717087893705) eps 30303/112761910000 N 38642 rate 9401829498339140625/556146657444889127300431125759688704880869376 slopes 1158449698890816875/60179143072269376 844619090525/153566799376 15042927197342625/60179143072269376
case 5 4 25 -24 1 k 19791561959826440878700313111317850273215224501 room 12847964688358878600 n 13383296550373831850 u 791662478393057635148012524452714010928608975 d 10595053716138206441300816520768804606436843175094712974934966250 h_j 43839918955710645476263551897 43839918955710645476263551898
case 5 4 25 -24 2 k 33695228395948669061211091255310067895236958901 room 21873721006764453600 n 22785126048712972475 u 1347809135837946762448443650212402715809478351 d 30710001049674521899307293773655921781846457735486627541884769975 h_j 43839918955710645476263551897 43839918955710645476263551898
case 5 4 25 -1 1 k 26075354892568339436098896806737079454351314549 room 705298971130914325 n 17632474278272858100 u 1043014195702733577443955872269483178174052576 d 18390920977601902810279948953106276279298967026407720281693699875 h_j 43839918955710645476263551897 43839918955710645476263551898
case 5 4 25 -1 2 k 39979021328690567618609674950729297076373048949 room 1081372151064479950 n 27034303776611998725 u 1599160853147622704744386998029171883054921952 d 43232200291658842375490771867709962289925137808698802600206023600 h_j 43839918955710645476263551897 43839918955710645476263551898
case 5 4 25 1 1 k 24203742723915943105001247016079235448881107701 room -654674688456899525 n 16366867211422488100 u 968149708956637724200049880643169417955244302 d 15845577727270618720068100450548756231827802156124276729179634325 h_j 43839918955710645476263551897 43839918955710645476263551898
case 5 4 25 1 2 k 38107409160038171287512025160071453070902842101 room -1030747868390465150 n 25768696709761628725 u 1524296366401526851500481006402858122836113678 d 39279130761592631048900104355571913723914206104722976473490438050 h_j 43839918955710645476263551897 43839918955710645476263551898
case 5 4 25 24 1 k 16583869220535613479889052567506247007995463349 room -10765646823343078800 n 11214215440982373725 u 663354768821424539195562102700249880319818527 d 7439003291366511965485374395955960746039138174892980666930324225 h_j 43839918955710645476263551897 43839918955710645476263551898
case 5 4 25 24 2 k 30487535656657841662399830711498464630017197749 room -19791403141748653800 n 20616044939321514350 u 1219501426266313666495993228459938585200687903 d 25141296207473004738741341826749363674130160940710064485363647950 h_j 43839918955710645476263551897 43839918955710645476263551898
base 2 5 12 T 16 gcd 4 j 37249 L 51682540549249 mu 258411 A,B,C (29878466514112, 20995662088683, 808411946454) eps 1349271/426694120000 N 9418 rate 2483441499506688/3706098383855477888569066794413952001 slopes 478055464225792/51682540549249 9018513072/1387488001 12934591143264/51682540549249
case 2 5 12 -15 1 k 95157659794871255751165792436112502437 room 3736216522416060 n 3985297623910452 u 5947353737179453484447862027257031401 d 31602632956448297067642186384642577781483442276647612 h_j 269168602905793524184968 269168602905793524184969
case 2 5 12 -15 2 k 154455233936558901968270861146735734453 room 6064442928203580 n 6468739123417140 u 9653452121034931373016928821670983402 d 83260884548497110453364300377319549684750787415727020 h_j 269168602905793524184968 269168602905793524184969
case 2 5 12 -1 1 k 79161357194019460972693101639755899459 room 207209783092428 n 3315356529478836 u 4947584824626216310793318852484743714 d 21870676871299903943519522320745483437869781140362476 h_j 269168602905793524184968 269168602905793524184969
case 2 5 12 -1 2 k 138458931335707107189798170350379131475 room 362424876811596 n 5798798028985524 u 8653683208481694199362385646898695715 d 66907948177078364916956471920992102390497481205647324 h_j 269168602905793524184968 269168602905793524184969
case 2 5 12 1 1 k 110760499189147859556971327932061088757 room -289922505445956 n 4638760087135284 u 6922531199321741222310707995753818045 d 42815948572483256485555398137244877941641416182533500 h_j 269168602905793524184968 269168602905793524184969
case 2 5 12 1 2 k 170058073330835505774076396642684320773 room -445137599165124 n 7122201586641972 u 10628629583177219110879774790167770046 d 100932323308179455281798516763873893101024223729440364 h_j 269168602905793524184968 269168602905793524184969
case 2 5 12 15 1 k 94764196588296064778498637135704485779 room -3720767805659700 n 3968818992703668 u 5922762286768504048656164820981530358 d 31341828603994463291388398301738085287941334905594796 h_j 269168602905793524184968 269168602905793524184969
case 2 5 12 15 2 k 154061770729983710995603705846327717795 room -6048994211447220 n 6452260492210356 u 9628860670623981937225231615395482359 d 82837223053420309675346352535936747496684497378707100 h_j 269168602905793524184968 269168602905793524184969
PASS 48 exact arithmetic cases; no tensor computation
--- END EXACT RAW LOG ---
