# Complete three-row pure-leaf fork exclusion, split-parent cost, and bounded frontier width

2026-12-10 JST. M/C/O: mathematical local and relative/conditional theorems, exact finite regressions; assigned H2 and original Erdős 1052 remain OPEN. Start research main bf7c6cc79c8861c568b8f0cd1ffcca40d72ce0f5, ledger 4ab83fdfe618c47be98119f7173fcd7078c11416; official main 7ebe19fa7d2184871fe587921ecf02cd57f8a239. Workflow, verification, source pointer and recent reports reread. Live original H2 definition on official reduction R3 at blob bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8, and public H2 and sibling H1 pages read; both e parities and all exact filters retained. PR169273 merged at 2d4d65e7a174a7b5b4c91becba28b861bb367b9c; PR42923 at cc913ee9e59872de1983bc519cb412219c9a636f; fixed-count PR42767 at 8291f7214d932e7707cee42d64fa26a3d883f8d7, all rechecked. The public H2 page lists both reductions and all four children open; sibling page likewise still open. Upper count page and Erdős Problems public index returned inaccessible on this retrieval; no claim of exhaustively verified current global tree, leases or competing PRs. No worldwide novelty claim.

Dependencies (paper-level unless separately marked in their own records): ../mixed-three-row-harmonic-20261210/PROOF.md (earlier fork and split residual analysis, harmonic factorial bound and minimum-base escape); ../fibonacci-checkpoints-20261210/PROOF.md (Fibonacci finite-jump lemma, nested/surviving pure leaf exclusion, .065 nested-block no-switch); ../exceptional-defect-checkpoints-20261209/PROOF.md (first-good Matveev bound); ../short-checkpoint-082-20261210/PROOF.md (one-ray interval bound); ../mixed-leaf-frontier-20261210/PROOF.md (explicit sieve constants and minimum repeated base); recent valuation-lattice results reviewed. These are not newly reverified in Lean in this session.

## 1. Setup and endpoint estimates

Binary prefix Q=2^k+d, positive odd d<2^k, relative gap g=d/2^k. A row with multiplier 2^h and odd consumption B|Q inserts p=2^h B-1, giving d_next=2^h*d-Q/B. The new labels are distinct ordinary primes and supplies are unique. A pure leaf consumes B=1. GOOD at exponent alpha means d<=D*2^(alpha*k), D>=1 integer. Put K_D=10^7*(1+ceil(log2 D)), and require k>=K_D for all late-block lemmas. For m<=3 rows between good endpoints, inherited Fibonacci jump theorem with C<=5 gives
 (1-alpha)k_end<=5k+40+d0, d0=ceil(log2(2D)).
Consequently at alpha=.082, z=log2 d<=.082001k and log2 d_end<.447k. At alpha=.025, z<=.025001k and log2 d_end<.129k (k_end<5.129k). All decimals are exact rational numbers. Every inserted label p exceeds 2^k/d because relative gaps are positive and decreasing and each update subtracts (1+g_current)/(p+1). A pure leaf ell=H-1, H=2^h, has h>k-z. A second independent new label r=Jb-1 has j+x>k-z, J=2^j,x=log2 b. Reordering independent rows preserves positivity: relative gaps equal fixed T divided by the corresponding partial abundance minus one; every partial subset has product at most the positive endpoint's product. A pure leaf surviving at the endpoint forces d_end>=2^(h-1)-1 by reduction of the power of two modulo H-1, impossible under either envelope. An absorbed pure leaf on a nested chain of <=3 rows is impossible by the inherited .082 nested theorem. Three-row new-vertex shapes containing an absorbed leaf are exhausted by nested chain, fork (two new children consumed by the third), or split (new parent consumes the leaf and old factors, independent new label survives). No other new-vertex topology is possible under unique supply.

## 2. Complete fork exclusion at alpha=.082, with no bound on old consumption

Two independent p=H-1 and r=Jb-1 merge into Lc*p*r-1, L=2^l, b,c odd, P=bc|Q. Let B=Q/b, C=Q/P, d1=Hd-Q, d2=Jd1-Bp, d3=Ld2-C, E=Jd-B. Then
 b*d2=HJbd-Q(H+Jb-1);
 E*d1=B*2^k+d*d2;
 d2+E=H*E-J*2^k;
 P*d3=LHJP*d-Q(Lc(H+Jb-1)+1).
Write m=min(k,h,j). Thus b*d2=d mod 2^m and P*d3=(Lc-1)d mod 2^m. All three defects positive.

**New bound on independent old consumption.** Since d3<2^(.447k)<Q and L>=2, d2=(C+d3)/L<Q and d2<=(B+d3)/2. Positivity of d1+d=Hd-2^k gives d1>=2^(k-z-1), using h>k-z and d<2^(k-z-1). Also d*d3<2^k, so d*d2<B*2^k. Therefore E>0 and E<4B*d. If x>2z+6, E<2^(k-z-3), B/2<2^(k-z-6) and d3/2<2^(k-z-3). Hence 0<d2+E<2^(k-z), contradicting its divisibility by 2^min(h,k). Thus x<=2z+6<.165k. This is an upper bound derived from the actual fork return, not a new assumed restriction.

The congruence b*d2=d mod 2^m has m>=k-z-x>=.752999k and d<2^m. If b*d2=d then b=1 by b|Q and gcd(Q,d)=1. Both p,r are then distinct Mersenne primes, h!=j. Interchange them to take h<j. The equality gives d(HJ-H-J)=2^k(H+J-1), whose valuation forces k=h. Then d=(H+J-1)/(J-1-J/H) strictly between 1 and 2 (H>=8, J>=2H), impossible. In every case b*d2>=d+2^m, so
 d2>=2^(k-z-2x)>d3.
The last step implies LP<2Q/d2<2^(z+2x+2); in particular l<z+2x+2.

**New fork-specific endpoint bound.** Let g0=d/2^k, g2=d2/2^(k+h+j). Because d2<Q and h+j>2k-2z-x, g2/g0<2^(1-k+z+x)<1/2. The decrement from the two independent rows is at most 4/min(H,Jb). Thus min(H,Jb)<=8/g0. If H<=Jb, obtain h<=k-z+3. From Jd=B+E<5Bd, also j<k-x+4. It follows k_end<3k+x+9.
If Jb<=H, then j<=k-z-x+3. The positive integer bE+d=Jbd-2^k is divisible by 2^min(j,k), so E>=2^(k-z-2x-1). Since HE=d2+B*r<Q+JQ<=2JQ, we obtain h<j+z+2x+3<=k+x+6. Together with the l bound this gives
 k_end<=3k+2x+11.
It holds in both orders. Thus log2 d3<=log2 D+.082 k_end<.274k, improving the generic .447.

Now P*d3<2^(z+2x+.274k+2) and (Lc-1)d<2^(2z+2x+2), both positive and below 2^m: the exponents with additive terms removed are <=.686001k and .494002k, while m>=.752999k. Thus P*d3=(Lc-1)d. Since P|Q and gcd(Q,d)=1, c=1 and b|L-1. Substitute into the last update:
 L*(b*d2-d)=2^k, b*d2=d+2^(k-l).
Using the independent expansion,
 d(HJb-Jb-H)=2^k(Jb+H-1)+2^(k-l).
Here k-l is a nonnegative integer, and l>=1 gives v2(HJb-Jb-H)=k-l.

For completeness, the prior residual argument extends verbatim to x<=.165k with the following explicit bounds.
* h<j: h=k-l; J=H V, L<d. Divide by H and rearrange:
 H*((d-L)bV-L)=dbV+d-L+1.
 Since d1+d is a positive multiple of H and d<H/2, d1>=H/2. As d2<Q, b<H, b*d2=Jb*d1-Q(H-1) implies Jb<4Q; thus bV<8L. RHS is positive and <8d^2+d+1<H, contradiction.
* j<h: j=k-l; H=J V, L<bd. Positive bE=Jbd-Q>=J-d>=J/2, since j<k and J divides Jbd-2^k. From b*d2=H*bE-Q(Jb-1), d2<Q gives H<4bQ and V<8bL. Divide by J:
 J*((bd-L)V-Lb)=bd+dV-L+1.
 RHS positive and <bd+8b^2*d^2+1<J, as 2x+2z<=.494002k while j>=.752999k.
* h=j: H=J, b+1<H; valuation gives k-l=h+v2(b+1). Let W=2^(k-h), V0=2^(k-l-h)<=b+1. Divide by H:
 H*(bd-W(b+1))=(b+1)d-W+V0.
 W<d, so RHS positive and <=(b+1)(d+1)<H. Contradiction.

Hence **all late <=3-row good-to-good forks absorbing a pure leaf are impossible at .082**, irrespective of old-factor sizes, cofactor, width, odd charge and intermediate defects. This strengthens the preceding .12k consumption obstruction to complete exclusion for this topology.

## 3. Split-parent consumption at alpha=1/40

Now alpha=.025, z<=.025001k, log2 d3<.129k. Two independent p=H-1,r=Jb-1, and new parent s=Lc*p-1 absorbs only p (r survives). Put P=bc|Q,C=Q/P,B=Q/b,U=LH,R=Lc+1, E=Jd-B. All labels distinct and prime. Intermediate after p and r has d2=Jd1-Bp as above; after p and s has D0=Ld1-Q/c, with d1=Hd-Q. Both orderings are admissible and all gaps positive. Exact identities:
 d3=L*d2-C*r=J*D0-C*s;
 P*d3=LHJP*d-Q(LcH+(Lc+1)Jb-(Lc+1));
 E*D0=C R 2^k+d*d3;
 c*d3+R E=UcE-RJ2^k;
 c*D0+R d=Uc d-R2^k;
 d2+E=HE-J2^k.
Here E>0 follows from E*D0 identity.

### 3.1 Stronger total old-consumption bound P>2^(k/5)

If log2 P<=.20k, then h,j>.774999k (using z<=.025001k), and
 P*d3=R*d mod 2^min(k,h,j),
 P*d3=d mod 2^min(k,h,j,l).
If l>=.35k, the second congruence implies P*d3=d, since log2(P*d3)<.329k. Coprimality then forces P=1, contradicting that r would be a surviving pure leaf. Otherwise l<.35k. Both sides of first congruence <2^min(k,h,j), with exponents <=.329k and .575001k+1. Thus P*d3=R*d, c=1 and b|L+1 by gcd; b>1 since r is not a pure leaf.

For the forced residual equality set R=L+1,U=LH,C=Q/b,r0=R/b. Then
 C[U(Jb-1)-RJb]=2^k(UJ-r0),                    (A)
 d*U*J*b=Q(U+RJb)-R*2^k.                       (B)
The right side of (A) has valuation k.
* j<h+l forces j=k. V=U/J>=2, (B) yields V(dbJ-Q)=R(bQ-1). Since bd>=3 and Q<2J, dbJ-Q>=bdJ/3, hence Vd<6R. Reduction mod J gives positive multiple Vd+R(bd-1)<3Rbd<J, contradiction.
* j>h+l forces h+l=k. V=J/U>=2, (B) yields Vb(dU-RQ)=Q-R>0. Thus d>R, both odd, and dU-RQ=(d-R)U-Rd>U since d^2<U. Left side >2U, right side <2U, contradiction.
* j=h+l, U=J. From (A), J>Rb+1 and k=j+v2(Rb+1). V=2^(k-j). If L>b+1, V<=b+1; otherwise V<=Rb+1<=(b+1)^2. Thus V<2^(.4k+3). Equation (A) gives J[bd-V(1+Rb)]=d(1+Rb)-VR. Each right term is smaller than J (bounds .575001k+2, .75k+4 while j>.774999k), forcing bd=V(1+Rb), impossible by parity.
This proves the strengthened P>.20k at .025. Residual argument credits the earlier .082 split analysis; new constants allow a larger consumption threshold.

### 3.2 NEW: the parent itself must consume c>2^(k/100)

Suppose y=log2 c<=.01k; then x=log2 b>.19k by section3.1. Let A0=d1>=2^(k-z-1), by the positive congruence d1+d=Hd-2^k.

If Lc<=8d then R<=9d, and c*D0+R*d is a positive multiple of 2^min(k,h+l)>=2^(k-z). Since R*d<=9d^2<2^(k-z-1), D0>=2^(k-z-1)/c. As d*d3<2^k<=C R2^k, the first cancellation identity gives E<4C R c d<=36B d^2. Hence R E<=324B d^3<2^(k-z-2) because x>.19k>4z+12. Also c*d3<2^(.139k)<2^(k-z-2), contradicting positivity and divisibility of c*d3+R E. Thus Lc>8d.

Now 2Q/d1<8d<Lc, so D0>L*d1/2>=L*2^(k-z-2). Cancellation yields E<8C(R/L)d<=16B d, and Jd=B+E<17B d. In particular
 j<k-x+6, E<2^(k-x+z+5)<2^(k-z-2).
As d2+E is a positive multiple of 2^min(h,k)>=2^(k-z), we obtain d2>=2^(k-z-1). Also
 Lc*d2=c*C*r+c*d3<QJ+c*d3<2QJ,
 so Lc<2^(z+3)J and R<2^(z+4)J<2^(k-x+z+10).
The positive c*d3+R E is divisible by 2^min(k,h+l), so R E>2^(k-z-1) (c*d3<2^(k-z-1)). Combining both bounds on E and R gives
 R>2^(x-2z-6), l>x-y-2z-7>.129998k-7>.129k,
 2x<k+3z+16, hence x<.538k and j>k-z-x>.436999k.
Thus d3<min(L,J). The endpoint C*s*r and the height imply d3=C mod min(L,J). If C<min(L,J) then C=d3; C odd and C|2^k_end forces C=d3=1. But both actual primes s,r>3 are 3 mod4, so their product cannot equal 2^k_end+1 (odd k_end forces factor3, even k_end forces odd prime factors 1 mod4). Otherwise C=d3+u*min(L,J), u>=1.

If J<=L put v=d-cu. Then E=Jv-c*d3>0, v>0. Dividing the exact identity c*d3+R E=UcE-RJ2^k by J gives
 0<Rv-(L/J)c^2*d3=(U/J)cE-R2^k.
It is divisible by 2^min(h,k) since U/J=H*(L/J). Yet it is <=R*d<2^(k-x+2z+10)<2^(k-z), contradiction (x>3z+10).
If L<J divide the same identity by L, using E=Jd-c*d3-cuL:
 0<(J/L)d-cu+cE=HcE-R(J/L)2^k.
Again a multiple of 2^min(h,k), but <Jd+cE<2^(k-x+y+z+7)<2^(k-z) (x>y+2z+7). Contradiction.

This proves **c>2^(k/100)** at .025. In particular a pure-leaf split cannot add a new persistent root for free: both b>1 (r cannot be surviving pure leaf) and c>1. No assumption on intermediate defects or bounds on actual cofactor, root count or charge. All local arguments hold for arbitrary odd initial charge, with unique ordinary supply and distinct prime labels.

## 4. Global frontier-width cap, logarithmic leaves, and fixed-width residual dynamics

Return to exact single-repeat-five E, 1<T=5^X/2^Y<2, 2X<=Y<3X. Initial odd charge 5^X, exponent Y, terminal a,d=1. Define J3 for an ordering as the number of overlapping triples of consecutive bad prefix occurrences, including the empty prefix if bad. Fix D>=1 and an upper bound J0 on J3, at alpha=.025 or .082 as specified. No bound imposed on the count of bad pairs or isolated bad occurrences. Long blocks between consecutive good checkpoints of length m>=4 contain m-3 such triples, so total rows in long blocks <=4J0. First good occurs by J0+2 rows. By the inherited first-good .15-Matveev bound with J=J0+2, X and hence Y are effectively bounded; first .025- or .082-good is also .15-good. The five-source exponent e is bounded by inherited all-length Fibonacci theorem, because its ordinary row count<=Y. Early short blocks (start k<K_D) contain at most 3K_D rows in total. These counts include initial separately. Charge spending rows <=X.

For alpha=.025, consider frontier width W=number of ordinary roots currently in the downward-closed prefix frontier (NOT number of leaves, antichain width of the full forest, or count of true source roots). Each row replacing u old ordinary roots by a new one changes W by 1-u. Late short block of <=3 rows with no pure leaf can increase width by at most the number of charge-spending rows (a new mixed leaf needs charge). If it includes a pure leaf, sections2-3 and inherited nested/surviving exclusions force split. Let u_b,u_c be old ordinary root counts in b,c, respectively. Its net change is 2-u_b-u_c. Since b,c>1, each zero root count requires charge spending in its respective row. Thus again net increase at most number of charge-spending rows. Starting width0 and summing these increments at good checkpoints and across exceptional initial/early/long rows gives width<=5J0+2+3K_D+X. Inside a remaining short block it can increase by at most 3 above starting width. Therefore
 **max_prefix W <= 5J0+3K_D+X+5**.
Combining with the first-good bound gives effective uniform W and bounded X,Y,e for fixed D,J0, even when there are arbitrarily many bad pairs (runs of two bad prefixes). This is NOT a uniform leaf-count bound: the same root may absorb newly generated leaves repeatedly.

At either .082 or .025, a late <=3 block containing a pure leaf is necessarily split, with exactly one pure leaf; h>k-z, so its endpoint exponent k_end>1.91k at .082, >1.97k at .025. Thus number of such blocks is logarithmic in a, not bounded independently of a. At .082 a convenient total ordinary leaf bound is
 L_total <= 5J0+3+3K_D+4X+ceil(log_(1.91)(a+1)).
Proof: initial/early/long rows contribute <=5J0+2+3K_D, mixed binary leaves <=X, late short pure leaves <=1+ceil(log_(1.91)(a+1)), five leaves <=Y<3X. At .025 replace 1.91 by 1.97. This is a relative estimate in the bounded-triple class, not a proof of official R2.H1.

Residual infinite-history theorem at .025: if actual E with fixed D,J0 and some bottom-up ordering of J3<=J0 admits unbounded a, fix initial X,Y by thinning the finitely many possibilities. The admissible histories ending in good checkpoints form a finitely branching tree (jumps length<=J0+3, finite height via finite-jump theorem, finitely many charge divisors/child subsets, distinct primes). Arbitrarily large a gives an infinite branch by Konig. On it eventually no initial/early/long blocks or charge-spending rows remain. Width nonincreasing at the checkpoints, hence eventually constant. Each remaining <=3 block either consists solely of pure unary rows, or is exactly a split with two distinct old frontier primes c=q, b=r and new
 p=2^h-1, q'=2^l*q*p-1, r'=2^j*r-1,
with q>2^(k/100) and c*b>2^(k/5). No additional old child and no new persistent root; constant width forces both u_b=u_c=1. This defines persistent root tracks. If eventually every block is nested on a single track then the inherited .065 four-row same-root eligibility/no-switch lemma applies by monotonicity and excludes infinite histories (fixed cofactor, one-ray unique predecessor, periodic prime obstruction). If only one track is updated infinitely often, all others eventually fixed and again there are only single-track blocks. Hence a divergent family with bounded J3 would force infinitely many mixed three-row blocks (decorated split or pure unary on >=2 roots) on >=2 infinitely updating tracks of bounded width. This removes width growth and all pure-leaf forks as possible late mechanisms, but does not exclude repeated decorated splits or pure multi-track three-row returns. Original R2.H1 and R2.H2 remain OPEN; no universal J3 bound. No count of mixed blocks asserted.

The local statements apply equally to 8|e sibling and its parent, and to arbitrary repeated-base alphabet when initial binary charge and exponent are fixed/bounded (or controlled by earlier bootstrap); for general moving alphabets the initial charge bound needs separate proof. Neither alpha choice is presented as a new premise of an official statement.

## 5. Quantitative whole-problem count bound for minimum repeated base escape

For any UPN with nonempty repeated odd base set R, let B=min R, N=|R| and T=sum_(r in R)1/(r-1). Inherit the explicit result of mixed-three-row-harmonic-20261210:
 K>=40, B>=2^J_K => T>(K+1)/8,
 J_K=max(408,(2^40 D_K)^2), D_K=24*2^(7K+22)*K^3*(2K)^(K-1).
No assumption on N or T in this implication. The earlier qualitative consequence was N/B^d->infinity for every fixed d if B->infinity. NEW explicit quantitative strengthening: put U=B(1+N). Since pi(t)<=9t/log t (inherited elementary estimate), partial summation over B<=r<=U and crude tail r>U give
 T <= 18/log U +18 log(log U/log B)+N/U
   <= 1+18 log(1+log(1+N)/log B)
for log B>=36. Indeed N/U<1/B. Consequently for every K>=40 and B>=2^J_K,
 **1+N > B^[exp((K-7)/144)-1]**.
This is an explicit increasing exponent, not a uniform bound on N.

For an asymptotic version use natural logs. For K>=40,
 log D_K=K log K+2 log K+(8K+21)log2+log24 <= K log K+7K
(using log2<3/4, log24<4, and 2log K+20<=K). Hence log J_K<=2K log K+16K. Set u=log log B, choose K=floor(u/(4log u)) for sufficiently large u (log u>=8, K>=40). Then log J_K<=u, so B>=2^J_K and T>u/(32log u). For all sufficiently large B, T-1>u/(64log u). Therefore
 log_B(1+N) >= exp((T-1)/18)-1 >= exp(u/(2304 log u))
for sufficiently large B, by e^(2v)-1>=e^v when v is sufficiently large. In particular
 **1+|R| >= B^exp[ (log log B)/(2304 log log log B) ]**
on every actual sequence with B->infinity once B is large enough. Also a+1>=N by dyadic valuation balance. This quantitative deduction is unconditional relative to the established paper-level sieve and pure-gap dependencies, with no additional bounded-cardinality or harmonic premise. It does not exclude B-divergent families, or families with fixed small B (such as H2). It contributes to upper odd-factor count target R1.H2.R3.H2 but does not close it. The earlier bounded-harmonic compactness theorem remains conditional; no universal T bound proved.

## 6. Verification and limitations

Exact BigInt checker check.mjs executed twice identically; immutable commit 30b9c742661b3fb4ccff0556c05bef2562e92067, blob d4f5b562d4f3edacffdfb2c8de6b1d25809e5ab1, read back exactly. Output:
{"profiles":6039,"positiveFork":6039,"positiveSplit":5994,"identities":48312,"congruences":24156,"forkInitialGap":6006,"forkEBounds":2,"forkLargeBChecks":0,"splitSmallConsumptionChecks":1,"splitLargeConsumptionChecks":1,"forcedEqualities":36,"residualCandidates":14742,"wordBudgets":32767,"widthControls":121,"rationalMargins":17}
The targeted small integer search located explicit arithmetic cases for the nonzero E-bound checks. The strict forkLargeBChecks branch had zero fixtures; not counted as tested. All finite controls (including composite labels and k below K_D) test arithmetic or combinatorics, not full UPN/H2 witnesses, not a proof by exhaustive search. General proofs are above; inherited Fibonacci, Matveev, sieve and pure-forest-gap arguments not newly Lean-certified. Local command check found neither Lean nor Lake, so no new kernel/axiom/official-checker result or submission, no active module changes. New research stored additively in research main, concurrent branch progress preserved after a 409 conflict. No new official node closed, no completion percentage.
