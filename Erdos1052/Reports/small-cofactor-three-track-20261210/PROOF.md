# Small-cofactor exclusion of mixed three-row blocks and leaf-alphabet harmonic compactness

2026-12-10 JST. M/C/O: paper-level mathematical local, relative and conditional results, exact finite regression. Original Erdős 1052 and assigned H2 remain OPEN. Start research main cda87444c6445d6a1d12655836dfae93345c271d, ledger f4d228a3ab331a4de41fa0d4ad10e9d90c45fa58; official main 5dc6c8747f706f77508860a7bdeff1ad8f7e643f. Exact original H2 and R2 source read at bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8 and f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6. Both e parities, e>=41, all literal residue and divisibility exclusions retained. Public assigned H2 and 8|e sibling pages read; both remain open and assigned H2 has two reductions, four open children. PR169273 (merge 2d4d65e7a174a7b5b4c91becba28b861bb367b9c), PR42923 (merge cc913ee9e59872de1983bc519cb412219c9a636f), PR42767 (merge 8291f7214d932e7707cee42d64fa26a3d883f8d7) rechecked merged. Public upper absolute-count page and original Erdős Problems page returned inaccessible; no full live tree, notes, lease or competing PR audit. Workflow/verification/source pointer and latest ledger/relevant reports reviewed, not an archive-wide independent reproof.

Dependencies: ../three-row-fork-width-20261210/PROOF.md (fork exclusion, split-parent lower bound, bounded frontier width under bounded bad triples and constant-width history classification); ../fibonacci-checkpoints-20261210/PROOF.md (Fibonacci jump and .065 pure nested no-switch); ../short-checkpoint-082-20261210/PROOF.md (independent pure two-row exclusion and one-ray cap); ../exceptional-defect-checkpoints-20261209/PROOF.md (first-good transfer bound); ../mixed-three-row-harmonic-20261210/PROOF.md (factorial leaf weights and harmonic tails); ../mixed-leaf-frontier-20261210/PROOF.md (sieve and minimum-base mixed-leaf mass); ../valuation-lattice-20261210/PROOF.md (latest general approach reviewed). Inherited paper-level theorems are not newly kernel-certified here.

## 1. Local setup

Binary prefix Q=2^k+d, positive odd d<2^k, relative gap g=d/2^k. A row consumes an available odd product B|Q, inserts a distinct ordinary prime p=2^h B-1, and updates d to 2^h d-Q/B. Pure unary means B is a single old ordinary root, with no odd charge spent; pure leaf means B=1. Throughout the following short-block lemmas, starting and ending checkpoints are GOOD at alpha=1/40=.025, i.e. d<=D*2^(k/40), with fixed integer D>=1. No intermediate goodness or defect cap is assumed. Let K=10^7*(1+ceil(log2 D)), k>=K, b=.025001, t0=.129. By the inherited Fibonacci jump lemma for <=3 rows, k_end<5.129k and d_end<2^(t0*k); write z=log2 d<=b*k. Indeed (39/40)k_end<=5k+40+ceil(log2(2D)). Every new label exceeds 2^k/d by positivity and monotonic decrease of the relative gap. Reordering independent rows preserves all these conditions by the partial abundance product identity. All decimal coefficients are exact rationals; displayed constant errors are absorbed by k>=K.

In a two-track block write Q=C*q*r where q,r are distinct old ordinary primes, C is the odd product of all unchanged ordinary roots and remaining charge. Put x=log2 r, y=log2 q, c0=log2 C; then k<x+y+c0<k+1. We prove complete mixed-three-row exclusion when C<=2^(k/100), including unbalanced roots. This restriction is on the unchanged cofactor, not on q or r, and is not claimed to hold on all actual H2 histories.

## 2. Decorated split: full exclusion with small unchanged cofactor

Let H=2^h, J=2^j, L=2^l. The three inserted primes are the pure leaf p=H-1, its parent s=L*q*p-1 (consuming q), and independent new r'=J*r-1. All h,j,l>=1. Write U=LH, R=Lq+1 so s=Uq-R, A=Cr, B=Cq, E=Jd-B, and d1=Hd-Q. Let D0=Ld1-A be the defect after p and s only; let d2=Jd1-Bp be the defect after p and r' only; f=d_end. All these defects are positive. Exact algebra:
 D0=Ud-RA,
 f=J D0-C s=L d2-C r',
 E D0=C R 2^k+d f,
 q D0+R d=U q d-R2^k,
 q f+R E=U q E-R J2^k,
 d2+E=H E-J2^k,
 r d2=d mod 2^min(k,h,j).
Thus E>0. The first new-label bound gives h>k-z and j+x>k-z. In addition r>1 divides Q, gcd(Q,d)=1.

### 2.1 General preliminary size estimates
Assume c0<=.01k. The positive d1+d=Hd-2^k is divisible by 2^min(h,k)>=2^(k-z), and d<<this modulus; hence d1>=2^(k-z-1).

If Lq<=8d then R<=9d, y<=z+3. Since qD0+Rd is a positive multiple of 2^min(k,h+l)>=2^(k-z), and Rd<2^(k-z-1), D0>=2^(k-z-1)/q. Also df<2^k. Cancellation gives E<4C R q d<=36B d^2, so R E<=324 B d^3<2^(.110004k+12) (use y<=z+3 and c0<=.01k). Meanwhile qf<2^(.154001k+3). Their positive sum is divisible by 2^min(h+l,k)>=2^(k-z), contradiction. Thus Lq>8d.

Since 2Q/d1<8d, this gives D0=Ld1-Q/q>Ld1/2. The cancellation identity implies
 E<8C(R/L)d<=16B d, J<17B,
 j<c0+y+5<k-x+6.                               (1)
The modulus in r*d2=d mod 2^min(k,h,j) is >=2^(k-z-x), since h>k-z, j>k-z-x. In the small-x case below d is smaller than this modulus. Equality r*d2=d is impossible by gcd(Q,d)=1 and r>1; thus for x<=.07k,
 d2>=2^(k-z-2x).
Also Lq d2=JQ-Cq+qf<2JQ, because Jr>2^(k-z)>>f and C>=1. Hence in that case
 l<c0+z+2x+7.                                   (2)

### 2.2 Small independent old root x<=.07k
By (2), l<.175001k+7, j>.904999k, so j-l>.729998k-7. Since j>=l, f=C mod L by the final product C*s*r'. Put v=(f-C)/L integer, |v|<2^(.129k+1). Then
 v=d2-(J/L)Cr,
 v+E=HE-J2^k-(J/L)Cr.
For m=min(h,j-l,k) we have Cq=Jd-E=v mod 2^m, hence C d=v Cr mod 2^m (because C^2 qr=CQ). Here Cr<=2^(.08k), Cd<=2^(.035001k), so |Cd-v Cr|<2^(.209k+3), while m>.729998k-7. Equality follows: d=v r. This contradicts gcd(Q,d)=1. No comparison of h and j was needed in this case.

### 2.3 Remaining independent root x>.07k
From (1), E<2^(k-x+z+5)<2^(k-z-1). The positive d2+E is divisible by 2^min(h,k)>=2^(k-z), giving d2>=2^(k-z-1). Consequently
 Lq<2^(z+3)J,
 l<c0+z+8,
 R<2^(k-x+z+10).
If x>=.16k then qf<2^(k+1-x+.129k)<2^(k-z-1). The positive congruence qf+R E modulo 2^min(k,h+l)>=2^(k-z) implies RE>2^(k-z-1). The two upper bounds E<2^(k-x+z+5) and R<2^(k-x+z+10) yield 2x<k+3z+16. Thus always x<.538k (automatically if x<.16k). Therefore y>.452k, j>.436999k, l<.035001k+8 and h-j>x-z-6>.044999k-6.

Put X0=J/L, Y0=LH/J, both integral powers of two, with X0*Y0=H. Then X0>2^(.401998k-8) and Y0>2^(.044999k-6). As in section2.2 put v=(f-C)/L. Since |v|<2^(.129k+1), E>0, and E+v is divisible by X0, the integer M=(E+v)/X0 is nonnegative. Also E<Jd so M<Ld+1. The exact quotient system is
 M+Cr=Y0 E-L2^k;
 H M-L2^k=M+Cr+Y0 v;
 Cq=X0(Ld-M)+v.
The left side M+Cr is positive and <2^(.549k+2), using l<c0+z+8 and Cr<=2^(.548k). If Y0>L2^k then Y0>=2L2^k and E>=1, contradicting this bound. Otherwise Y0 divides L2^k and therefore divides M+Cr; hence Y0<=M+Cr. It follows
 |M+Cr+Y0 v| <=(M+Cr)(1+|v|)<2^(.678k+5).
But this integer is divisible by min(H,L2^k)>=2^(k-z). Thus H M=L2^k and M>0. Now Cr=-Y0 v-M>0 forces v<0; positivity f=C+Lv>0 gives -Lv<C. As h>k-z, M=L2^k/H<Ld. Multiplying
 Cq=X0(Ld-M)+v, Cr=-Y0 v-M
shows
 Cd = -M v mod min(X0,Y0,2^k).
However 0<Cd+M v<Cd<=2^(.035001k), whereas the modulus exceeds 2^(.044999k-6). Contradiction.

This proves complete decorated-split exclusion at alpha=.025 whenever C<=2^(k/100), without a lower bound on either old root, no intermediate defect bound, and no hypothesis about mod3 classes. Neither cofactor smallness nor bounded bad triples has been established for all original H2 solutions.

## 3. Pure mixed two-plus-one block with small unchanged cofactor

Let Q=Cqr as before, q updated twice consecutively on its own track (other independent row may be interleaved), first to p=Hq-1, then to s=Lp-1=Uq-R with U=HL,R=L+1, and r updated once to r'=Jr-1. All new labels prime. Assume c0<=.01k. For the balanced case alone we also assume q,r,p,s,r' are all 1 modulo3. This latter premise holds in sufficiently late charge-free histories of the original E: at most one ordinary row can consume ordinary 3, and no row can reuse it; labels 2 modulo3 require such consumption. If the special alphabet contains 3, charge-free tails cannot spend it either.

Put d1=Hd-Cr, D0=Ld1-Cr=Ud-RCr, E=Jd-Cq, d2=Jd1-Cp, f=d_end. All positive by admissible reordering. Algebra:
 f=J D0-C s=L d2-C r',
 E D0=C R 2^k+d f,
 r' D0=U2^k+r f,
 q d1+d=H q d-2^k,
 q D0+R d=U q d-R2^k,
 q d2+E=H q E-J2^k,
 q f+R E=U q E-RJ2^k,
 r E+d=J r d-2^k.
New-label lower bounds: h>k-z-y and j>k-z-x.

If l,j>=.13k then f=C mod min(L,J), and f,C below that modulus force f=C=1 (C odd divides 2^k_end). Then the two actual final prime labels s,r'>3 are both 3 modulo4, whose product cannot be 2^k_end+1: for odd k_end that number is divisible by3, for even k_end its odd prime factors are 1 modulo4. Hence min(l,j)<.13k. In the remaining proof all logarithmic exponent comparisons use this bound.

### 3.1 Singleton old root small: x<=.20k
Here j>.774999k, so l<.13k. The positive rE+d is divisible by 2^min(j,k), giving E>=2^(k-z-2x-1). Since df<2^k, the cancellation identity gives D0<2 C R 2^k/E<2^(.565001k+3). Also r f<2^(.329k). But the positive D0+r f=Jr D0-U2^k is divisible by 2^min(j,k)>2^(.774999k), contradiction. No mod3 premise used.

### 3.2 Double-updated old root small: y<=.20k
Write S=h+l and m=min(h,k)>=k-z-y>.774998k. If S<=k, then R d<U/2 because h>k-z-y>>z. The positive qD0+Rd divisible by U forces D0>=U/(2q). Cancellation gives E<4 C R2^(k-S+y)<=8C2^(k-h+y)<2^(c0+z+2y+3). Also l<=k-h<z+y. Hence R E<2^(.660002k+4), while q f<2^(.329k). Their positive sum is divisible by 2^min(S,k)>=2^(k-z-y), contradiction.

If S>k and l<=z+y+3, then Rd<2^(2z+y+4)<<2^k. The positive qD0+Rd divisible by 2^k gives D0>=2^(k-y-1). Now E<4 C R2^y, hence RE<2^(.660002k+10), and qf+RE is a positive multiple of 2^k, contradiction.

Finally S>k and l>z+y+3. From q d1+d divisible by 2^m we have d1>=2^(m-y-1)>=2^(k-z-2y-1); thus 2Cr/d1<2^(z+y+3)<L and D0>L d1/2. Cancellation gives
 E<8C2^k/d1<=2^(c0+z+2y+4)<2^(m-1).
Positive q d2+E divisible by 2^m implies d2>=2^(m-y-1). Since Ld2=C r'+f<2 C Jr (the prime r'>2^(k-z)>>f), this yields
 l<c0+j+x-m+y+2<j+k-m+3<=j+z+y+3.
Together with min(l,j)<.13k, always l<.13k+z+y+3. Consequently RE<2^(.790002k+8), and again qf+RE is a positive multiple of 2^k smaller than 2^k. No mod3 premise used in section3.2.

### 3.3 Balanced remainder x,y>.20k
Here x,y<.8k+1, so h,j>.174999k-1 and l<.13k. The final product shows f=C R mod 2^min(h+l,j); both f and C R<2^(.14k+1) lie below that modulus. Thus f=C R and C=1, since C is odd and divides Q_end and f. Substituting gives
 U J d = U q + R J r.
If h+l != j the right side has 2-adic valuation min(h+l,j), contradicting that of the left. If h+l=j, use the stated mod3 hypothesis: p=Hq-1,s=Lp-1,r'=Jr-1, with all these labels and q,r equal to1 modulo3, force h,l,j odd. Then h+l is even and cannot equal j. Contradiction.

Hence no late pure mixed two-plus-one block at .025 with small unchanged cofactor in the late charge-free mod3 regime. This uses no root balance hypothesis: the two small-root cases were separately proved.

## 4. Three independent pure unary rows need a large untouched cofactor

Let three distinct old roots r_1,r_2,r_3 have independent updates p_i=2^h_i*r_i-1, Q=C*r_1*r_2*r_3=2^k+d, endpoint f=Q_end-2^k_end. All new-label bounds h_i+log2 r_i>k-z hold.

Claim: all h_i>=.13k, without assuming a bound on C. If h_3<.13k after renaming, then log2 r_3>.844999k, so for P=r_1*r_2 we have log2 P<.155001k+1. Thus h_1,h_2>.819998k-1. Let E=2^h_3*d-C P be the positive defect after updating r_3 alone. From the final product,
 P*f=E mod 2^min(k,h_1,h_2).
Both positive sides are below the modulus (log2 E<.155001k, log2(P*f)<.284001k+1). Hence P*f=E, forcing P|2^h_3*d and contradicting gcd(P,d)=1, P>1.
All three heights therefore >=.13k. The final product gives f=-C mod 2^min(h_i) (three minus signs). Since f+C>0 is a multiple of that modulus and f<2^(.129k), necessarily
 **C>2^(.129k)** (k>=K).
This excludes any late independent three-root block with small or fixed untouched cofactor, even if the old roots are arbitrarily unbalanced. No mod3 restriction used.

## 5. Consequences for the original H2 and its sibling

Fix D,J0 and consider actual single-repeat-five E whose binary history admits an order with at most J0 overlapping triples of consecutive bad prefixes at alpha=.025, as in the preceding three-row-fork-width report. This is an ADDITIONAL conditional class, not an assumption on official H2. Inherit first-good bound on X,Y, and uniform maximum prefix frontier width <=5J0+3K+X+5, plus finite branching of the good-checkpoint history tree. If a is unbounded, thin to fixed X,Y, use Konig to get infinite admissible history. Eventually no early/long blocks or charge spending, and the width is constant at the checkpoints. Each remaining block is either pure unary or a decorated split as in section2; all old root tracks persist at the checkpoints.

**New residual theorem: at least THREE distinct persistent root tracks must be updated infinitely often.** If at most two are updated infinitely often, all other tracks eventually fix their labels and their product times the remaining odd charge is constant. In every mixed block between those two, its untouched cofactor C is this fixed integer, so C<=2^(k/100) eventually. A decorated split is excluded by section2. A pure two-plus-one is excluded by section3: after the finitely many occurrences involving ordinary3 and its supplier, all changing old and new labels are 1 modulo3 (if 3 absent there is no such supplier). A pure independent two-row block is excluded by the inherited .082 theorem, since .025-good implies .082-good. No three-distinct-root block remains if only two tracks change infinitely often. Thus all sufficiently late blocks act on a single track, in nested chains of <=3 rows. The inherited .065 no-switch lemma excludes switching between consecutive such blocks, by monotonicity. A final one-ray history with fixed odd cofactor A and recurrence d'=2^h d-A cannot be infinite with infinitely many good endpoints: once d>A, relative defect stays bounded away from zero; otherwise odd defects lie in a finite set and have unique predecessor, so eventual periodicity and affine modular return to a starting prime create a composite. This is the inherited single-ray argument.

In particular any family in this bounded-triple class with a uniform frontier width <=2 is finite, by the same compactness proof (the full family, not merely individual infinite histories). A family with unbounded a and bounded triples requires at least three infinitely changing tracks; if exactly three, no late mixed block can update all three (section4 with fixed cofactor), so mixed blocks always touch only two and leave a macroscopic third active root. More generally in an infinite history of width W, every sufficiently late mixed block touching two roots has C>2^(k/100), and each touching three distinct roots has C>2^(.129k). As fixed charge and frozen roots contribute a fixed logarithmic amount, some other infinitely changing track omitted from such a block has log2(label)>k/(200W) for all sufficiently late mixed blocks. This gives a mass constraint on omitted tracks, not their number over an entire path.

An effective window bound also follows: in a late charge-free constant-width good-checkpoint stretch with all involved labels 1 modulo3, suppose at most two persistent tracks are updated over the entire stretch, starting exponent s. Their complementary product is constant and <=2^(s+1). Once k>=M=max(K,100(s+1)), all mixed blocks are excluded. If the stretch crosses M, its first crossing exponent is <=6M by the inherited <=3-row Fibonacci estimate. The remaining stretch is single-track by the no-switch theorem. Its final exponent is bounded by the inherited one-ray cap U_rho(6M), with rho=39/40 and U_rho(v)=ceil((P(v)+v+4+d0)/rho), P(v)=v+(v+2)2^(v+1)(2^(v+1)+2), d0=ceil(log2(2D)). If no crossing, the endpoint is below M and covered by the same cap. Thus bounded-width histories cannot indefinitely recycle just two tracks. Neither this window bound nor the residual theorem supplies an absolute bound on W or J3 across all solutions, or excludes arbitrary three-plus-track histories. Original H2 and both children remain OPEN.

All local statements apply without the original e parity/dyadic filters, hence to sibling 8|e and their parent, and to general UPN with bounded initial binary charge/exponent when the corresponding conditional history assumptions hold. No claim that these hypotheses hold universally. No new official node closed.

## 6. General UPN: only the harmonic weight of repeated bases used at ordinary leaves is needed

Let R be all repeated odd prime bases of ANY UPN, P the odd exponent-one bases, and S_leaf the subset of R that divides s+1 for at least one ordinary leaf s (a vertex with no ordinary children). Define T_leaf=sum_(r in S_leaf)1/(r-1). No bound on total R, its cardinality, values or total harmonic weight. Every leaf has s+1=2^h prod_(r in S_leaf) r^w_r with h>=1; distinct leaf labels give distinct products. With c(s)=omega(odd(s+1)), summing smooth products with exactly j distinct odd factors gives sum 1/(s+1)<=e_j((1/(r-1))_(r in S_leaf))<=T_leaf^j/j!, exactly as the inherited factorial-weight argument. The point is that unused repeated bases never enter this sum.

Therefore if T_leaf<=T0, for K1>=1,J>=2,
 sum_(ordinary leaf s>=2^J)1/(s-1)
 <= E_(K1)(J)+2 sum_(j>K1) T0^j/j!,
where E_(K1)(J)=D_(K1)/sqrt(J)+1344*2^(-J/8) is the inherited all-prime sieve bound for c(s)<=K1. Partition ordinary forest into upward disjoint leaf-started paths by choosing one ordinary child per nonleaf. Each edge obeys p_next-1>=2(p-1), so for low leaves s<2^J the reciprocal high tail above M>=2^J is <=2/(M-1) per path, at most 2^J paths. Each high-leaf entire path contributes <=2/(s-1). Repeated prime-power tail <=3/sqrt M unconditionally (split base at sqrt M and sum reciprocal squares). Thus
 **sum_(odd prime-power component t>M)1/t <=2^(J+1)/(M-1)+2 E_(K1)(J)+4 sum_(j>K1) T0^j/j!+3/sqrt M.**
Choose K1, then J, then M to make this uniformly as small as desired. This weakens previous bounded-total-harmonic-mass assumption to bounded harmonic mass of the actual leaf-used bases; arbitrarily many repeated bases not used at leaves may contribute an unbounded total harmonic sum.

Additionally let A_B be ordinary vertices whose full ordinary descendant trees use no repeated-prime charge above B. Partition complement into paths choosing non-A_B child where available. Starts with ordinary children have all such children in A_B and their own charge from some r>B; selecting one distinct child q gives start p+1>=2r q, p-1>=Bq and total path reciprocal bound <=(2/B)sum_(q in A_B)1/q<2/B. Other starts are mixed leaves above 2B-1 and controlled by the uniform leaf tail. Thus the mass of ordinary vertices depending on high repeated-base charge vanishes uniformly under just T_leaf<=T0. Repeated powers with base>B contribute <=1/B unconditionally. The inherited rational-gap and diagonal limit argument now works with this weaker premise: along an a-divergent family, component membership can be stabilized, the limiting odd abundance is 2, and its component set must be infinite (otherwise eventual inclusion of a finite product equal to2 contradicts the actual odd abundance<2). Bounded pairwise overlap of distinct odd-component sets gives family finiteness under the same T_leaf premise by forcing arbitrarily many components below a common finite threshold. No universal T_leaf bound or exclusion of general infinite limits.

## 7. Minimum repeated-base escape forces superpolynomially many bases actually used at leaves

Let B=min R for R nonempty. Inherit minimum-base high-complexity mixed-leaf theorem:
 for K1>=40, B>=2^J_(K1) with J_(K1)=max(408,(2^40 D_(K1))^2), D_(K1)=24*2^(7K1+22)*K1^3*(2K1)^(K1-1),
 the mixed leaf mass with c(s)>K1 is >=2^-38.
This theorem did not assume a bound on any harmonic sum or repeated-prime count. Applying the factorial bound with T_leaf rather than T_total gives
 **T_leaf>(K1+1)/8 whenever B>=2^J_(K1).**
Otherwise 2 sum_(j>K1) T_leaf^j/j! <=(16/7)*(3/8)^(K1+1)<2^-38, using factorial lower bound and geometric ratio <=1/8. Thus in every B-divergent actual family T_leaf->infinity, regardless of unused repeated primes.

Let N_leaf=|S_leaf|. Since every such base >=B, partial summation using pi(t)<=9t/log t and U=B(1+N_leaf) yields, for log B>=36,
 T_leaf<=18/log U+18 log(log U/log B)+N_leaf/U
       <=1+18 log(1+log(1+N_leaf)/log B).
Consequently
 **1+N_leaf>B^[exp((K1-7)/144)-1] whenever K1>=40 and B>=2^J_(K1).**
In particular N_leaf/B^d->infinity for every fixed d>=0 along B->infinity. The quantitative exponent also gives the same prior asymptotic lower bound with N_leaf replacing total repeated-base count (by the calculation in three-row-fork-width section5). This is strictly a bound on bases actually appearing at ordinary leaves; the necessary growth cannot be achieved just by adding repeated bases unused at leaves. If T_leaf bounded then B bounded. Fixed small B and unbounded leaf harmonic mass, or infinite rational-abundance forest limits, remain unresolved. No new unconditional a/count cap and no solution of upper R1.H2.R3.H2.

## 8. Verification and scope

Exact BigInt checker check.mjs executed twice with identical output, commit 776c9394c326120a2317575afb4d2a01e55eb8d0, blob eb669d9b8cd20295a4988739edfeae743d36ab02, readback exact:
{"profiles":32400,"positiveDecorated":18473,"positivePure":4200,"decoratedIdentities":225600,"pureIdentities":37800,"decoratedCongruences":56400,"pureCongruences":16800,"quotientSystems":17846,"quotientProductCongruences":39948,"exactCancellationFixtures":7,"smallCProfiles":28800,"smallEndpointProfiles":7,"positiveCancellationBounds":0,"tripleProfiles":4000,"tripleCongruences":16000,"leafSubsets":64,"leafWeights":256,"margins":22}
These counters overlap; profiles include composite labels and small k, not full E or H2 witnesses. Zero positiveCancellationBounds count explicitly NOT credited as a tested branch; exact general inequalities proved above. The checker tests algebraic identities, quotient congruences, residual equality fixtures, rational coefficient margins, and factorial weights, not an exhaustive verification of large admissible blocks. Inherited analytic/number-theoretic dependencies are not newly Lean-certified. Local command check found neither lean nor lake, no new kernel/axiom/official checker or submission. No worldwide novelty or completion percentage. Both unrestricted X regimes, both official R2 children and original H2 remain open.
