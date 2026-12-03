# Erdős 1052 — bounded local charge without any leaf-count hypothesis

2026-12-02 JST. M = paper argument, C = executed exact numerical verification, O = open. The original H2 and official assignment are unchanged. This report gives an effective bound for the number and multiplicities of odd exponent primes from bounded charges on all prime-power packets, and closes the all-packet W<=3 class without a leaf hypothesis. It does not prove the general absolute bound on a.

## 0. Provenance and scope

The first attempt to retrieve the shared index/ledger this turn returned HTTP 429. No remote overwrite was attempted. Last previously retrieved index blob 9f2b67a992aa5ffe9f874c499fa78db58c0702fc and ledger blob 712acf203d3d0911fb9752bed7880e770dab355e are NOT asserted current. The locally preserved previous forced-parent and selected-one-leaf reports and their SHA256SUMS were read and checked in full. Earlier result X>=21 (transfer20_b4_20261202/README.md, blob 8a6ab07962bd54ca4340be89243689b1001f3759), as recorded in the preceding public index and previous report, is a prior proof input, not re-executed here. Original pinned H2 b4cacd7f1dd8fc29de375938c713eb77fdb3a623, parent bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8. Existing exact supply and packet identities reused. No literature-wide novelty claim; current concurrent research could not be checked. No prior certificate counts recounted.

## 1. Exact setup and elementary bounds

Use the positive exact balance

    (2^a+1)(5^e+1) prod_P(p+1) = 2^(a+1) 5^e prod_P p,

with distinct ordinary primes P (primes other than 2 and 5). Each ordinary prime has exactly one supplier. The downward complete forests D2,D5 are disjoint. Write a=b*u, b=2^v2(a), u odd. For d|u let Q_d=Phi_(2bd)(2), with ordinary-root complete forest D_d. For vertex p put h=v2(p+1), t=v5(p+1). Define H_d=sum h, W_d=v5(Q_d)+sum t, and F_d=prod_{p in D_d}(1+1/p). The ordinary forests of all these factors are disjoint (even when they share factors 5 in the source). Hence X=sum_d W_d, F(D2)=prod_d F_d, Q_d F_d=2^H_d 5^W_d. These are identities on the original problem, not relaxed assumptions. In particular every F_d>=1. Write R_d=Q_d/2^(b phi(d)), U_d=R_d F_d, so U_d is a dyadic lattice value 2^z*5^W_d for some integer z.

From e odd, 2 mod4 or 4 mod8, respectively, the actual five source contains the complete component 3, 13->7 or 313->157->79, since 8 does not divide e. Thus F(D5)>=320/313. Exact balance implies

    F(D2)< C=313/160.

For b=1, the base packet is 3, W_1=0, F_1=4/3, and every other packet is 3-free. Its combined product budget is C_odd=939/640. The H2 filters force every prime of odd a to be >=11 (exclude multiples of 3,5,7 for odd a). For b=2 the base is 5, with W_1=1 and F_1=1. The dyadic filters of H2 exclude b=4, so the other case is b>=8 (indeed actual b>=2^20).

For d>1 put c=d/rad(d), M=b*c, y=2^-M, sigma=mu(rad(d)). Möbius inversion gives

    R_d=prod_{j|rad(d)} (1+y^j)^mu(rad(d)/j).

The j=1 factor is (1+y)^sigma, and the remaining y^j have total <=S=y^3/(1-y^2). The product inequalities give

    (1+y)^sigma*(1-S) <= R_d <= (1+y)^sigma/(1-S),
    1-y < R_d < 1/(1-y),   sign(R_d-1)=sigma.

For completeness these strict coarse bounds also hold at y=1/2: the sum over remaining j is over finitely many odd indices >=3 and is strictly less than S. For sigma=-1, (1+y)^(-1)(1-S)>=1-y, because S<=y^2 for y<=1/2; the upper bound (1+y)^(-1)/(1-S)<1, since S<y/(1+y) (at y=1/2 still strict). For sigma=+1, the lower bound is >1; the upper bound <=1/(1-y) follows from S<=y^2. In particular sign is as stated. For a maximal or nonmaximal prime-power d=q^j the exact expression is simpler:

    M=b*q^(j-1), R=(1+2^(-Mq))/(1+2^-M)<1.

## 2. Charged-packet facts used in the proof

A pure packet means W=0, so all vertices t=0 and source is 5-free. Any pure 3-free forest has odd h at every vertex: all ordinary vertices are 1 mod3, since a vertex 2 mod3 would have child 3. Leaves are distinct Mersenne primes 2^h-1, h odd>=3, and primality requires h prime. Partition into upward paths by choosing one child at every internal vertex. The path product starting at leaf ell is <=(ell+1)/(ell-1), by telescoping since next label >=2*ell-1. Separating h=3,5 and all odd h>=7 gives the safe bound (4/3)(16/15)/(1-1/48)=1024/705. No bound on h, number of leaves or length is imposed.

For b=1 and q>=11 every prime-power packet is charged. If W=0, U is a power of 2 strictly between R and 2, hence U=1 and F=(1+y)/(1+y^q). For j=1, F>= (3/2)/(1+2^-11)>1024/705, impossible. For j>=2, M odd>=11, every leaf exponent h>M, since otherwise its single factor exceeds 1+y. Odd h implies h>=M+2. Then all leaf paths have combined product <=1/(1-2y/3) (sum of all odd leaf weights 2/(ell+1) is 2y/3). But (1+y)(1-2y/3)>1+y^3>=1+y^q since 1-2y-3y^2>0. Contradiction.

For any even b and pure q-power packet with j>=2, M even>=6, the exact pure ratio F=(1+y)/(1+y^q)<4/3 excludes 3. Every leaf has odd h>=M+1. If there is no leaf of exponent M+1, all have h>=M+3, giving F<=1/(1-y/3), whereas (1+y)(1-y/3)>1+y^3>=1+y^q. Consequently a pure q-power packet with j>=2 requires M+1 to be prime. This follows just from the elementary chain bound; the paper proof covers arbitrary branching.

For b>=8 we use the previously proved forced-parent lemma and its consequences (locally preserved forced_parent_20261202/README.md, SHA256SUMS checked). All squarefree packets, including the base, are charged, and for each q^m||u at least ceil(m/2) of the q-power packets q,q^2,...,q^m are charged. The proof forces an edge (2^(M+2)-3)->(2^(M+1)-1) in any pure negative packet; residue exclusions of M+1 and the forced parent rule then give the stated density. This prior lemma does not require one leaf. It is a paper input, not new formal kernel acceptance. For b=2, q!=3, the above elementary pure q-power lemma already forces a charge at every odd j>=3 since 2q^(j-1)+1 is a proper multiple of 3.

## 3. Main new general theorem (M): bounded prime-power charges bound tau(u)

Fix integer W0>=1. Assume ONLY W_(q^j)<=W0 for all odd prime powers q^j dividing u, not just maximal ones. No bound on b, e, X, the largest prime of u, leaf count, depth, or on the charges of other packets is assumed. We show that omega(u), all v_q(u) and tau(u) have effective upper bounds depending on W0 alone.

Set T_w=5^w/2^floor(log2(5^w)) for 1<=w<=W0; each T_w strictly between 1 and 2 by unique factorization. Define

    eta = min(T_w-1)>0,
    eps = min(1-T_w/2)>0,
    B = least integer >=8 with 2^-B<eps.

For any charged q-power packet with M>=B, the exact R>1-2^-M>T_w/2 forces U>=T_w. Since R<1, F>=1+eta. Thus the global product bounds the number of such charged packets. For a squarefree q-power packet d=q with b>=B, the prior high-b forced-parent lemma forces charge, so this bound applies.

For b<B, put c_b=2^b/(2^b+1). For 0<=w<=W0 let Umin(b,w) be the least value of 2^z*5^w strictly larger than c_b, which is computable by repeated halving. Set

    g=min_{b<B, b power of 2; 0<=w<=W0}(Umin(b,w)/c_b-1)>0.

This is a minimum over finitely many positive rationals. For d=q prime, R=c_b(1+2^(-bq))>c_b and U>=R, hence F >=(1+g)/(1+2^(-bq)). Choose the least integer Q>=3 with 2^-Q<=g/(2+g). For q>=Q and b<B this yields F>=1+g/2. Put delta=min(eta,g/2)>0 and J=max{j>=0:(1+delta)^j<2}. Both are effectively computable by rational arithmetic. There are at most J distinct q>=Q, because the individual prime-power packet factors multiply and F(D2)<2. Consequently

    r=omega(u)<=rmax=Q-1+J.

There are at most J charged q-power packets with M>=B, across all q. For each fixed q there are at most B indices with M<B, since M>=3^(j-1)>=j, so each q-power chain has at most B+J charged packets.

For b>=B, prior high-b density gives v_q(u)<=2J. For b=1, all q-power packets are charged, giving v_q(u)<=B+J. For even b<B use the elementary pure-packet prime-exponent constraint of section 2. Choose any prime r0|b+1. For q!=r0, indices j=1+l(r0-1), l>=1, have M+1 a proper multiple of r0 by Fermat's little theorem. For q=r0 choose any prime s0|b*r0+1; s0!=r0, and indices j=2+l(s0-1), l>=1, give M+1 a proper multiple of s0. Each such index j<=v_q(u) is charged; the respective period lengths are <=b(b+1) (since r0<=b+1, s0<=b*r0+1). Thus in all cases a common conservative bound is

    mmax=B*(B+1)*(B+J+1)+1,
    v_q(u)<=mmax,
    Omega(u)<=rmax*mmax,
    tau(u)<=(mmax+1)^rmax.

There is no claim of an absolute bound on the individual prime q or on b. In particular the latter inequality is stronger in scope than bounding tau(u) by a function of X: X need not be bounded if other packets have arbitrary charges.

**Corollary:** if all W_d<=W0, then X<=W0*(mmax+1)^rmax. Therefore, on any collection of exact H2 solutions, uniform boundedness of X is equivalent to uniform boundedness of max_d W_d. In any sequence with X->infinity the maximum local packet charge tends to infinity. This does NOT remove the fixed-X binary multi-path difficulty or prove the original absolute a bound. The W0=0 case is excluded by prior X>=21. The bounds are intentionally conservative; sample exact parameter evaluations for W0=1..8 are supplied.

## 4. Stronger theorem for W0<=3: all-parity contradiction (M/C)

Assume W_d<=3 for every d|u. We prove X<=19, contradicting the earlier independent H2 result X>=21. No one-leaf hypothesis anywhere. Use the following exact comparisons; audit.py and verify.py verify all numerical parts. Let C=313/160 and C_odd=939/640 as above.

### b=1 (odd a)

All q>=11, and every q-power packet is charged by section 2. For d=q, R=(2/3)*(1+2^-q)>2/3. Among 2^z5^w, 0<=w<=3, the smallest value strictly above 2/3 is 25/32. Thus each q contributes at least

    L1=(75/64)/(1+2^-11).

For j>=2, M>=11, R>1-2^-11 and R<1/(1-2^-11). For w=1,2,3 the largest normalized lattice value below 1 is respectively 5/8,25/32,125/128; all are below R. Therefore U>=5/4, F>=G1=(5/4)*(1-2^-11). Exact L1^3>C_odd, L1^2*G1>C_odd, L1*G1^2>C_odd. Hence r<=2; if r=2 both multiplicities equal1; if r=1 its multiplicity <=2. Include u=1. In all cases tau(u)<=4. Base W=0, so X<=3*(4-1)=9.

### b=2

For any squarefree d>1 with negative sign, y=1/4 and S=1/60, so R>=59/75>25/32 and R<= (4/5)/(59/60). Across w=0,1,2,3, the smallest lattice U above 59/75 is 125/128. Every such negative squarefree packet has

    F>=L2=(625/512)*(59/60)=7375/6144.

If r>=3 there are at least four distinct negative squarefree packets (three individual primes and their triple). But L2^4>C, contradiction; hence r<=2.

For any nonsquarefree packet, M>=6 and R>63/64, R<64/63. If charged, U>=5/4 (again all lattice values below1 are <=125/128), so F>=G2=315/256. A positive nonsquarefree packet cannot be pure: R>1 implies U>=2 and F>=63/32>C. Thus it must be charged. These bounds hold whether or not 3 belongs to the packet.

If r=2 and multiplicities m1,m2, two negative squarefree packets already consume L2^2. Since L2^2*G2^2>C, at most one charged nonsquarefree packet can occur. There are m1*m2-1 positive nonsquarefree packets with both primes present, all charged. Therefore m1*m2<=2, tau(u)=(m1+1)(m2+1)<=6, and X<=1+3*(6-1)=16.

If r=1, the first negative packet consumes L2. Since L2*G2^3>C, at most two charged nonsquarefree q-power packets can occur. If q!=3, all odd j>=3 are charged by section 2, giving floor((m-1)/2)<=2, hence m<=6. If q=3, 27|u is impossible independently: 13 and279073 are distinct primes dividing 2^54+1 (13|2^6+1); 279073+1=2*139537, both labels prime; 139537+1 and13+1 are divisible by7, duplicating supply. The four primality and divisibility assertions are independently verified by trial division/sieve. Thus q=3 has m<=2. In either case tau(u)<=7 and X<=1+3*(7-1)=19. For u=1, X=1.

### b>=8

Every squarefree packet is charged by the prior forced-parent lemma. For every charged packet M>=8, R>255/256 and R<256/255, so U>=5/4 and F>=Lh=(5/4)*(255/256)=1275/1024 (the base also satisfies this since R=1+2^-b). Since Lh^4>C there can be at most three charged packets. Thus 2^r<=3, i.e. r<=1. For r=1 at least ceil(m/2) q-power packets are charged as well as the base, so ceil(m/2)<=2 and m<=4. Including u=1 gives tau(u)<=5 and X<=15. H2 excludes b=4, so all b have been covered.

Combining the three cases yields X<=max(9,19,16,15)=19, impossible because X>=21. The extra hypothesis here is ALL local packet charges <=3, unlike the previous selected-one-leaf theorem which only restricted the base and maximal prime-power packets. The hypotheses of those two results are not equivalent, and neither result is an unconditional proof of H2.

## 5. Verification and limitations (C/O)

`python audit.py > verification.json; python verify.py > independent.json; bash RUN.sh`. Python 3.10+ standard library. Actual independent output: 8 general parameter rows, 224 parameter checks, 4 lattice rows, 9 rational comparisons, 19 finite multiplicity vectors, four exact primality checks with an independent sieve through 279073. Both JSON outputs reproduced byte-identically. The general statements follow from the paper proofs above, not from finite regressions. The earlier local forced-parent and half-unit manifests were verified, but earlier calculations not counted as new. Exploratory multi-leaf target separation (`explore_gap.py`) at cutoff 10000 left survivors for several targets (e.g. 75/64 and625/512); no proof of their separation or of arbitrary multi-ray rational limit obstruction is claimed. The exploratory script is not a proof input. Lean/lake absent, new K=0, no axiom audit. Original H2 remains open, especially unbounded local charge and fixed-X multiple infinite binary paths, and the general absolute a cap. No official assignment, lease, beat/note or submission changes. Full source/verification and pending append entries are locally preserved. Remote API 429 at start, no live publication claimed.

Sources: pinned original H2, preceding shared ledger/index and transfer20_b4 report (X>=21); locally preserved forced_parent_20261202/README.md (high-b forced edge and charge density); previous half_unit_cap_20261202 report (one-leaf result and scope). All new arguments above are explicit, using only elementary integer identities, Graham's chain estimate proved here by telescoping, and Fermat's little theorem. No new external conjectural inputs.
