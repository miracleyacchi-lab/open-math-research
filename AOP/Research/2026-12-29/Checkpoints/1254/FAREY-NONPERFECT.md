# Exact sign-compatible scalable packet dispatcher, and ordinary balanced nonperfect infinite family

2027-01-01 JST. Arithmetic consumer of actual scalable binary packet theorem /tmp/aop-scalable-balanced-binary-packets-unbounded-denominator-20270101.iKTai5/PROOF.md SHA616cf2b32decec07a3e776a106d4ffb4e09cb3fc893c7da41fb55d3b4173eb5f (itself subject to independent audit). No new unverified tensor rank assumption. Exact iff for THIS same-sign packet decomposition method only, not iff actual AOP. Both prescribed critical ranks consumed independently.

## 1. Exact bounded integer cone decomposition

Given positive integers k,d, K>=1, let lambda=d/k, and
  l_K=max{a/b<=lambda : 0<=a,b<=K, (a,b)≠(0,0)},
  u_K=min{a/b>=lambda : 0<=a,b<=K, (a,b)≠(0,0)}.
As usual b=0 denotes infinity (allowed upper); 0/1 allowed lower. Choose primitive integer vectors for these extrema. For literal total mixed populations (n,m)=(n_D,n_R), n,m>=0 (not both zero), desired lower sign n*k<=m*d:
  n/m<=l_K
is NECESSARY AND SUFFICIENT for exact additive decomposition (n,m)=sum_j c_j(a_j,b_j), c_j nonnegative integers, each 0<=a_j,b_j<=K not both zero, a_j*k<=b_j*d. For upper n*k>=m*d, the exact criterion is n/m>=u_K with every packet a_j*k>=b_j*d. Axis packets mean ordinary pure receivers for lower or pure donors for upper. Necessity follows linear inequality from extremal ray, each summand ratio within, convex cone closed under addition.

Sufficiency by Stern-Brocot unimodular path: initialize l=(0,1), u=(1,0), determinant of column pair l,u=-1, target bracketed. At each step form med=l+u. If either coordinate >K, stop. Any integer vector strictly between l,u has positive integer coordinates in unimodular basis l,u, hence coordinatewise >=med, so no feasible bounded vector between. Thus current l,u are exact extrema. Otherwise compare med to lambda:
- if med<lambda replace l by med;
- if med>lambda replace u by med;
- if equal, both extrema med (target exact bounded), stop.
Every update retains determinant ±1 and bracket. Finitely terminates (each update increases a coordinate, both in finite box). Keep lower update sequence from (0,1) to l_K, and upper sequence from (1,0) descending to u_K. Consecutive rays in lower sequence are determinant ±1, because det(l,l+u)=det(l,u); same upper. If target exact, append it to other side too (same determinant argument). Both chain rays inside coordinate bound and correct side. For given integer (n,m) inside that side's covered cone, choose adjacent rays bracketing its slope. Their determinant ±1 implies inverse integral, so (n,m) uniquely nonnegative integer combination of the two rays (real nonnegative by cone, integer by determinant). On boundary just one primitive ray repetition. Thus at most TWO distinct packet TYPES are sufficient, although their multiplicities can be large. All-zero count trivial. This proves exact method-only iff.

No huge sweep needed: implement path with Euclidean quotient jumps. Write l=(a,b),u=(c,e), alpha=d*b-k*a>=0, beta=k*c-d*e>=0. If either zero reached exact target. Else mediant comparison alpha versus beta. When alpha>beta, maximal lower jump j=min(floor(alpha/beta), boxcap) where boxcap=min{floor((K-a)/c) when c>0, floor((K-b)/e) when e>0}; update l->l+j u. If j=0 bounded stop. When beta>alpha similarly upper jump j=min(floor(beta/alpha), floors for u+j l). Equality alpha=beta implies mediant exact if within box, otherwise stop. Unrestricted jumps are literal Euclidean quotient updates of (alpha,beta); bound-limited jump ends next step because next med exceeds box. No individual bounded slope sweep. Intermediate rays l+i u, i=0..j (or u+i l) have consecutive determinant ±1 and remain in box/correct side, so chain stored compressed. To decompose using a bracketing jump segment, express target count vector as U*l+V*u with integer U,V>=0. For lower segment slope between l and l+j u, 0<=V<=j U. If U>0, i=floor(V/U), rem=V-i U. If i=j then rem=0 and use U*(l+j u); otherwise use (U-rem)*(l+i u)+rem*(l+(i+1)u). Upper analogous exchanging rays. This is exact integer constructive decomposition with only two types, no enumeration of intermediate rays needed. Ray 0/1 or1/0 handled directly.

## 2. Consumption by ordinary actual rank

Given balanced prescribed A<=B<=C<=2A, A>=65536,C even, each critical rank r floor/ceil separately, t0=floor(2r/C), t=t0+1, n=r-(C/2)t0,m=C/2-n. Actual local raw room donor k=tL-2H, receiver d=2H-t0L. Nonmixed same-sign pattern and local binary exact already resolved by true binary theorem. In mixed case k,d>0, require min(k,d)>=A/16. Scalable packet K=floor(A/10000). If §1 exact test succeeds at appropriate sign, partition literal slab identities as indicated integer multiplicities (any selected labels/groups), each admissible nonaxis packet true scalable rank theorem. Pure-axis groups ordinary raw independent/full as true binary local oracle. Each packet has actual rank-open on unrestricted common labels and its own first-axis controls; intersect all finite packet opens, independent disjoint source/recipient support controls, actual Schur block gains. Hence global critical exact rank. If both literal criticals pass (or same-sign pure known), ordinary all ranks follow by deleting/appending actual marks. Needs no lower-upper interpolation claim for unproved critical. The exact failed-dispatch interval is lower l_K<n/m<=lambda, upper lambda<=n/m<u_K (when mixed and other guards true); method failure only, NOT actual tensor defect. Outside moderate balanced parity guard this dispatcher is not asserted.

## 3. Infinite NONperfect ordinary both-critical family (direct exact decomposition)

Take any integer A>=440000 with A≡64 mod196, B=A,C=3A/2. Then A divisible4,C even,A<=B<=C<=2A. Let N=C/2=3A/4, L=2A-2. x=2r*/C=4A²/(7A-4), exact arithmetic division
  x=4A/7 +16/49 +64/[49(7A-4)] = T+44/49+eta,
because A≡1 mod7, T=floor(4A/7) integer and eta=64/[49(7A-4)]>0 small (44/49+eta<1). r*=N x. Since A≡15 mod49, N*44/49=33A/49 has fractional part 5/49. Let z=floor(33A/49). Then
  r*=N*T+z+5/49+N*eta,
and 0.24 <5/49+N*eta<0.25 (N*eta=48A/[49(7A-4)], bounds immediate at A>=440000); in particular genuinely nonperfect. Lower r_L=N*T+z, upper r_U=N*T+z+1. Both have t0=T, since 0<z<z+1<N at this range. Populations (n_L,m_L)=(z,N-z), (n_U,m_U)=(z+1,N-z-1).

Exact donor/receiver ratios for each r:
  d/L = x-T +2(r*-r)/L,
  k/L = 1-d/L.
So d/L>44/49 for lower. For upper d/L<44/49 because r_U-r*>3/4 > L*eta/2=(A-1)*64/[49(7A-4)] < 64/343 < .19. Both d/L in [.89,.91] by same small bounds, hence k,d>0 and min(k,d)>=.09L>=A/16. Therefore mixed exact packet thresholds satisfy lambda_L>=44/5 and lambda_U<=44/5.

Lower population ratio is <=44/5 since z<=44N/49. It is also >=35/4 since z>=44N/49-1>=35N/39 (difference N/1911>=1). Hence lower population count exact nonnegative integer combination of adjacent primitive (35,4),(44,5) with det -1. Both packet ratios <=44/5<=lambda_L. Upper ratio >=44/5 since z+1>=44N/49, and <=9 since z+1<=44N/49+1<=9N/10 (difference N/490>=1). Hence upper count exact integer combination of (44,5),(9,1) with det -1. Both >=44/5>=lambda_U. Packet sizes <=44<=floor(A/10000) by A>=440000. Thus both literal critical ranks satisfy actual packet theorem; BOTH actual ranks expected, ordinary all ranks exact for every such A. This is arbitrary growing minimum and true nonperfect not solely generic upper; only a proven sufficient infinite family, no claim not covered by separate earlier literature. No repeated tensor seeds or Lean claim.

For illustration ONLY, fixed A=B=1000056,C=1500084 (A≡64 mod196) lower r=428619674827, populations 673507,76535, k=204092,d=1796018, exact count decomposition 5*(35,4)+15303*(44,5). Upper r=428619674828, populations673508,76534,k=204094,d=1796016, decomposition15298*(44,5)+44*(9,1). These integer arithmetic values are not numerical tensor rank tests. All symbolic proof above independent of example.

Independent review requested of bounded Stern-Brocot iff, literal exact sign and nonperfect arithmetic, and consumption of scalable physical theorem after its peer acceptance.
