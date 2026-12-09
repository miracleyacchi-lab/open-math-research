# Nested short returns, moving-source bootstrap, and uniform reciprocal-moment tails

2026-12-10 JST. M/C/O: mathematical proofs of the stated local and relative/conditional theorems; exact finite arithmetic regression; original Erdős 1052 and assigned H2 OPEN. Research start main 60ea2422592f662fa7bec2f498f37cb053c1f894, ledger 219ae8a713031617425a6fc91fcaac59ba2a3d18. Official main da526503d3f38c6235460633ca3602316c2babba; PR169273 merged, merge 2d4d65e7a174a7b5b4c91becba28b861bb367b9c. Official Contents API returned 429 on first ancestor file; no repeat of that failed official read. Used live public Left to Solve exact statements for assigned H2, its sibling R3.H1 (8|e with additional filters), parent H3, child R2.H2, upper R1.H2 and R1.H2.R3.H2. The original target retains both e parities, e>=41, all exact dyadic, residue and divisibility restrictions. The local theorems below do not require any of those filters. No complete tree/PR audit or global priority assertion.

Dependencies: ../short-checkpoint-082-20261210/PROOF.md (short-block finiteness at alpha=.082, fixed arbitrary odd initial charge), ../exceptional-defect-checkpoints-20261209/PROOF.md (finite-jump inequality), ../derived-source-events-20261209/PROOF.md and ../overlap-compactness-20261209/PROOF.md (rational gaps and fixed-alphabet tails), ../pure-forest-gap-20261209/PROOF.md and ../sparse-coupling-reachability-20261209/PROOF.md (pure forest, moving repeated base motivation). Classical fixed-component finiteness: Subbarao-Warren 1966 DOI 10.4153/CMB-1966-018-4; also official R1.H2.R3.H1 proved (PR42767). Graham 1989 squarefree odd part classification covers R empty. No archive-wide independent reproof.

## 1. Nested blocks of arbitrary fixed length: a consumption obstruction

Use exact binary prefix Q=2^k+d, 0<d<2^k odd, relative gap g=d/2^k. A row inserts p=2^h B-1 and d_next=2^h*d-Q/B. Endpoints are GOOD at exponent alpha, i.e. d<=D*2^(alpha*k), with D>=1 integer. Each inserted label satisfies p>1/g at the beginning of the block because g decreases and each update subtracts (1+g_current)/(p+1) while leaving it positive. In particular h+log2 B>k-log2 d for the first row. Let rho=1-alpha, C_m=ceil(log2(4 max(1,m))), d0=ceil(log2(2D)). Inherit the finite-jump estimate
 rho*k_end<=2^m(k+C_m)-C_m+d0.
It permits every intermediate defect, and follows by sorting added labels, rational integral gap >=2^-k_i, and remaining tail <=2m/(p_next+1).

A nested block of m rows is one in which every row after the first consumes the immediately preceding new prime, and possibly additional old factors and remaining odd charge. Denote the cumulative OLD product consumed through row i by P_i (P_1 divides Q, P_i|P_(i+1)|Q), S_i=sum_(j<=i) h_j, H_j=2^h_j. Then Q_i=(Q/P_i)*p_i, d_i=H_i*d_(i-1)-Q/P_i. Define the affine coefficient
 I_i=sum_(l=1)^i (P_i/P_l)*2^(S_i-S_l).
Do not confuse I_1=1 with the first old consumption P_1. Iteration gives the exact identity
 P_i*d_i+I_i*d=2^S_i*P_i*d-I_i*2^k,
a positive multiple of 2^min(S_i,k). Put z=log2 d, u=log2 P_1, theta=z+2u.

Lemma (any fixed length). Assume positive intermediate d_i, d_m<Q, and
 k >= (m(m-1)/2+2)*theta + 2m(m-1)+2(m-1)+ceil(log2 m)+1.
If first p_1>2^k/d, then for every 1<=i<=m,
 d_i>=2^(k-i*theta-4i).
Proof: backwards d_(i-1)=(d_i+Q/P_i)/H_i<Q, since H_i>=2 and d_i<Q. Thus H_i*d_(i-1)<2Q<2^(k+2). From h_1>k-z-u, positive P_1*d_1+d divisible by 2^min(h_1,k), and d<=2^(k-z-u-1) by the assumed inequality, obtain d_1>=2^(k-z-2u-1). For the induction, if d_i>=d_(i-1)/2 the lower bound propagates. Else Q/P_i=H_i*d_(i-1)-d_i>H_i*d_(i-1)/2, hence
 P_i*H_i<2Q/d_(i-1)<2^((i-1)*theta+4(i-1)+2).
For each 2<=j<i use H_j<2Q/d_(j-1)<2^((j-1)*theta+4(j-1)+2). Since I_i<=i*P_i*prod_(j=2)^i H_j, this proves
 log2 I_i<log2 i + (i(i-1)/2)*theta+2i(i-1)+2(i-1).
As z<=theta, the assumed inequality gives I_i*d<2^(k-theta-1). The positive congruence has modulus >=2^(k-z-u)>=2^(k-theta), so P_i*d_i>=2^(k-theta-1). Using the upper bound on P_i gives d_i>2^(k-i*theta-4i+1), as required. All logarithms only abbreviate exact size comparisons, and no bound on an intermediate defect was assumed.

Consequently, for any fixed m, alpha, eps>0, if a b>alpha can be chosen with
 (m(m-1)/2+2)*(b+2eps)<1,
 alpha*2^m/(1-alpha)+m*(b+2eps)<1,
then for every fixed D and sufficiently large k there is NO nested good-to-good return of <=m rows with P_1<=2^(eps*k). Indeed z<=b*k for sufficiently large k, theta<=(b+2eps)*k, and the finite-jump estimate bounds log2 d_end by alpha*2^m/rho*k+O_(D,m,alpha)(1). In particular d_end<Q, and it contradicts the lemma's lower bound. This is a fixed-length theorem, not one uniform in m for a fixed alpha.

Concrete 3-row result: alpha=41/500, b=.082001, eps=1/200, K=10^7(1+ceil log2 D). At k>=K and m<=3, rho*k_end<=8k+28+d0 implies k_end<8.72k and d_end<2^(.716k). theta<=.092001k, the lemma's coefficient condition 5*.092001<1 holds including additive terms, and lower bound 2^(.723997k-12)>2^(.716k). Thus P_1>2^(k/200). Includes a pure leaf P_1=1, even if it is subsequently consumed by the chain with additional old children or charges. Does not assume a leaf count, width or intermediate envelope. Does not cover a mixed chain/independent-row or newly branching block.

## 2. Independent blocks and surviving leaves

An independent block of m<=3 rows consumes disjoint old products b_i with P=prod b_i|Q, and consumes no newly inserted label during that block. Then Q_end=(Q/P)*prod (2^h_i*b_i-1) and
 P*d_end = (-1)^m*d mod 2^min(k,h_1,...,h_m).
At alpha=.082 and k>=K from section 1, any surviving pure Mersenne leaf ell=2^h-1 has h>k-z (new label>2^k/d), ell|Q_end and d_end>=2^(h-1)-1 by reduction of 2^k_end modulo ell. Since d_end<2^(.716k), impossible. This excludes surviving pure leaves in ALL <=3-row topologies.

If an independent block had P<=2^(k/10), each h_i>k-z-log2 b_i>=(1-.082001-.1)k=.817999k, while P*d_end<2^(.816k). The absolute difference (or positive sum for odd m) in the congruence is smaller than its modulus, as the margin .001999k absorbs the factor 2. For odd m the sum cannot vanish. For even m, P*d_end=d, hence P=1 by gcd(Q,d)=1 and P|Q. All rows would be surviving pure leaves, contradiction. Thus P>2^(k/10) for independent short blocks. General fixed m version follows by requiring alpha*2^m/rho+2eps+b<1, with b>alpha, replacing .1 by eps.

No theorem here bounds the number of mixed three-row blocks or the number of longer bad excursions; no claim of an unconditional leaf or exception cap. These are direct restrictions on the high-defect histories left by the .082 criterion.

## 3. All-source charge conservation without fixing any repeated prime base

Let n=2^a prod_(r in R) r^e_r prod_(p in P) p be ANY unitary perfect number with a>=1, nonempty R (odd repeated bases, e_r>=2) and ordinary primes P of exponent one. Set S={2} union R, e_2=a. Valuation balance gives each ordinary prime exactly one supplying row and multiplicity one there. If its supplier is ordinary, that label is strictly larger: p+1 even divisible by an odd child q implies p>=2q-1>q. Thus every ordinary vertex belongs to the complete ordinary forest D_s attached to a special source s. Write w_(sr)=v_r(s^e_s+1)+sum_(p in D_s) v_r(p+1) for each s,r in S; all ordinary factors cancel inside each forest and
 T_s=(1+s^-e_s)*F(D_s)=C_s/s^Z_s,
 C_s=prod_(r in S,r!=s) r^w_sr,
 Z_s=e_s-w_ss,    prod_(s in S) T_s=2.
Every T_s in (1,2) since |S|>=2 and each factor >1. Thus Z_s>=1, for if Z_s<=0 then T_s is an integer. Column sums are sum_s w_sr=e_r+1_(r=2). In particular Y=Z_2 is the total dyadic valuations from nonbinary rows minus 1. For any nonempty proper I subset S,
 prod_(s in I)T_s =
 2^1_(2 in I) * prod_(s in I,r notin I) r^w_sr /
                     prod_(s notin I,r in I) r^w_sr.
This follows by cancellation of internal edges and is in (1,2). The two cross products are coprime (disjoint prime alphabets). If 2 notin I both must exceed 1: zero incoming gives an integer >=2, zero outgoing gives <=1. Therefore all proper source cuts have both directions of supply; earlier strong connectivity of the full graph credited. No restriction on the number of repeated primes.

For a downward-closed prefix A of D_s, let k_s=Z_s+sum_(p in A)v_s(p+1). Cancelling prefix children leaves
 T_s/F(A)=Q_s/s^k_s=1+d_s/s^k_s,
where Q_s is the frontier prime product times the unspent cross charge (integer coprime to s), d_s=Q_s-s^k_s>0. Terminal k_s=e_s, d_s=1. For odd s some rows have zero own height; all arguments in sections 4-5 allow this. For s=2 the dynamics is exactly the earlier binary history with arbitrary odd initial charge C_2. This supplies the bridge to several official branches, including e divisible by 8, other sole repeated bases, and multiple repeated bases.

## 4. Elementary finite-component gap and unconditional relative outside cap

For a rational T=u/v in (1,2], positive integer components t_1<=...<=t_m, t_i>=2, F_j=prod_(i<=j)(1+1/t_i), D_j=prod_(i<=j)t_i, define
 A(m,v)=(8 max(1,m) v)^(2^m-1), delta(m,v)=1/(2v A(m,v)).
If F_m<T, then T-F_m>=delta(m,v). If F_m=T, then D_m<=A(m,v). Proof: every proper prefix F_j<T has gap at least 1/(vD_j). If some next t_(j+1)>=8 m v D_j then the tail difference F_m-F_j<=2 sum_(i>j)1/t_i<=1/(4vD_j). At the first such event D_j<=(8 max(1,m)v)^(2^j-1), since before it D_(i+1)<8 m v D_i^2. Thus gap >=1/(2v A(m,v)); equality F_m=T impossible. If no event, D_m<=A(m,v), giving the claimed strict gap or exact product bound. For m=0 strict gap >=1/v and equality T>1 impossible. This standard finite-component gap is rederived; it is not itself a new absolute finiteness theorem.

NEW general relative statement: let U be ALL odd prime-power components outside binary forest D_2, including every repeated prime power. Each contributes >=1 to the external dyadic valuation, hence m=|U|<=Y+1. Exact product
 prod_(t in U)(1+1/t)=2/T_2=2^(Y+1)/C_2
has reduced denominator C_2<2^(Y+1). Therefore
 prod_(t in U)t <= (8(Y+1)2^(Y+1))^(2^(Y+1)-1).
In particular bounded Y implies uniform bound on ALL repeated prime powers and all ordinary labels in the nonbinary forests, with NO assumption on the alphabet or its cardinality. Conversely if every repeated component <=M then all descendants of its plus-source have label <=M+1, and all external components distinct and <=M+1. Thus Y+1<=(M+1)*log2(M+2). For ANY family of nonsquarefree-odd-part UPN, bounded Y iff bounded repeated prime powers. This is an unconditional relative cap, not an absolute bound on Y or a. It extends the old one-repeated-base fixed-exponent statement to arbitrary variable repeated alphabets. In particular Y bounded allows thin to fixed full nonbinary data.

First-good with bounded external count: if a binary good prefix contains j rows, its product with U has m+j integer factors and equals 2/(1+g). Therefore for rho=1-alpha,
 rho*k <= log2(4D)+(2^(m+j)-1)*log2(8 max(1,m+j)).
No prime-base restriction. In particular bounded external component count and bounded first-good j imply bounded Y by elementary arithmetic (no Matveev). With binary adjacent bad pairs bounded at .082, j<=J0+1; bounded initial charge and Y then allow the inherited short-checkpoint finite-history proof. This proves finiteness for this additional class even with moving repeated bases.

## 5. Simultaneous moving-source bootstrap

Fix integers B>=2,J>=0,D>=1 and rational 0<=alpha<1. Suppose |S|<=B and every source (including 2) admits a good prefix of <=J ordinary rows, where d_s<=D*s^(alpha*k_s). No bound on prime labels, repeated exponents, outside component count, total vertices or depth. Claim: all source initial scales s^Z_s and charges C_s are uniformly bounded, without fixing any prime alphabet or using logarithmic form estimates.

Proof: choose such a prefix A_s for each source. For any nonempty remaining I subset S let T_I=prod_I T_s and F_I=prod_I F(A_s). T_I in (1,2] and F_I<T_I, product of at most BJ integer factors. If the denominator of T_I is v, section 4 yields T_I-F_I>=delta(BJ,v). On the other hand,
 T_I-F_I = T_I*(1-prod_I(1+g_s)^-1)
 <=2 sum_I g_s <=2BD * max_(s in I) (s^k_s)^(-rho).
Thus at least one s in I satisfies s^k_s <= (2BD/delta(BJ,v))^(1/rho).
Its initial denominator s^Z_s and prime s are <=this bound (Z_s>=1); C_s<2s^Z_s. Remove that s from I; new target T_I/T_s has reduced denominator <=v*C_s. Repeat at most B times, initial target=2 denominator1. Explicit uniform recursion V_0=1,
 M_j=(2BD/delta(BJ,V_j))^ceil(1/rho), V_(j+1)=2V_j*M_j,
for j=0,...,B-1. Delta decreases in v; all M_j,V_j positive integers. All s^Z_s<=max_j M_j, all C_s<2max_j M_j. No arithmetic independence or fixed alphabet required. This bootstrap uses the exact multi-source product 2, not a product of independently chosen arbitrary ratios. The new contribution is iterative elimination of source ratios and charges in the moving-base case, rather than the standard rational gap itself.

Corollary: fix B,J,D,J0. In addition to |S|<=B and first good <=J rows for every odd source at alpha=.082, suppose the binary forest admits an order with <=J0 adjacent bad pairs at the same envelope. Its first good occurs by J0+1; use max(J,J0+1) in bootstrap. Thus Y,C_2 bounded. The local .082 theorem and counting argument of short-checkpoint-082-20261210 apply to this arbitrary odd initial charge: charge-spending rows <=Omega(C_2), long blocks <=J0 (length<=J0+2), early blocks finite, no late pure leaves, merges bounded, and all consecutive remaining pure blocks stay on one ray. Inherited one-ray interval bound and finite-jump bound yield effective a cap. Alternatively once Y bounded, section 4 proves the alphabet and all nonbinary data range over finite computable sets; use the existing fixed finite alphabet .082 result. Since a+1=sum over odd prime powers v2(t+1), odd component count<=a+1. Fixed-component finiteness (or section 4 exact-product argument for all prime powers with target2) yields finite n. Thus a conditional finiteness theorem for general UPN with moving repeated primes and multiple repeated bases, allowing arbitrary later defects in odd-source histories. All filters in the assigned H2 and its sibling are unnecessary in this theorem. The bounds B,J,J0 are NOT proved universally. This does not close any official node.

## 6. Arbitrarily many repeated bases: reciprocal-moment tails and common components

New extension of overlap-compactness and Graham path-tail method: no fixed alphabet and no bound on |R|. For any fixed integer W>=0 assume only the moment sum_(r in R) r^(-1/2)<=W. Each ordinary leaf ell has ell+1=2^h prod_R r^w, h>=1; distinct leaves give distinct products. Therefore
 sum_leaves (ell+1)^(-1/2)
 <= 1/(sqrt(2)-1) prod_R (1-r^(-1/2))^-1
 < C_W=3*2^(6W).
Indeed r>=3, r^-1/2<3/5, -log(1-x)<=x/(1-x)<3x, and ln2>1/2. (For empty R the same strict constant 3 suffices.) Partition ordinary forest into increasing paths by selecting one child at each nonleaf. Each starts at a distinct smooth leaf and obeys p_next-1>=2(p-1). A path with leaf<=M has high tail <=2/(M-1); number of such leaves <=C_W sqrt(M+1). For a high leaf ell>M, whole path <=2/(ell-1)<=4/(ell+1). Summing gives for M>=4
 sum_(ordinary p>M)1/p<=8 C_W/sqrt(M+1).
For repeated components r^e>M, the total reciprocal is <=3/sqrt M: split r<=sqrt M (<=sqrt M terms each <=1/M) and r>sqrt M (sum 1/r² over all integers beyond floor sqrt M <=1/floor sqrt M<=2/sqrt M). Consequently for all odd prime-power components t of any such UPN,
 sum_(t>M)1/t <= 32*2^(6W)/sqrt M.
This controls tails uniformly even when the number and identity of repeated bases varies, unlike the fixed alphabet/count bound; a bounded W is an additional hypothesis, not known for all UPN.

Write C=32*2^(6W), H(M)=(8 C M^M)^2. If 2^a>=8 M^M, then some odd prime-power component lies in (M,H(M)]. Otherwise low prefix F has rational denominator <=M^M (distinct component values), F<2, gap>=1/M^M. But full odd abundance=2/(1+2^-a) and high tail gives
 2-F < 2^(1-a)+2C/sqrt(H(M)) <= 1/(2 M^M),
contradiction. This gives all-size bands independent of the number of repeated components. Iterate H to force arbitrarily many low components in every sufficiently large-a member, and unbounded pairwise overlap in any a-divergent family under the moment hypothesis. In detail, if all distinct family members share at most K odd prime-power component values, iterating K+1 bands from M=4 and taking sufficiently large a yields a common finite cutoff with >=K+1 components for every such member. Select least K+1; pairwise overlap forbids the same selection twice, so finitely many large-a members. Small-a members finite by fixed component count. Equivalently any infinite such family contains pairs with arbitrarily large common-component overlap. By diagonal stabilization of membership of integer component values and uniform reciprocal tails, an a-divergent family has a subsequence with infinite limiting odd component set and convergent abundance 2. A finite limit would eventually be included and already have abundance2, contradicting full odd abundance<2. This extends fixed-alphabet compactness, not a proof that the limiting infinite set is impossible. It may include infinitely many repeated bases or ordinary labels. No assertion that W is uniformly bounded.

## 7. Scope and validation

Official hierarchy at public retrieval: original problem open; R1.H2 open (nonsquarefree odd part); R1.H2.R3.H1 fixed-count theorem proved, R1.H2.R3.H2 absolute odd-prime count open; R1.H2.R1.H1.R1.H2.R1.H3 parent of R3.H1/R3.H2 open; sibling R3.H1 open (8|e branch); assigned R3.H2 open, two alternative reductions; assigned R2.H1/R2.H2 open. R1.H2.R1.H1.R1.H2.R1.H4 is broader other-one-repeated-base branch (comment on parent H3 page; exact H4 standalone not independently retrieved). New local theorem covers all their domains but requires endpoint goodness and specified topology. The moving-source theorem has explicit B,J,J0 premises; moment-band theorem requires W; neither an absolute leaf/internal-exception cap nor universal adjacent-pair bound was proved. No new official submission, lease changes or old-fork writes.

Exact BigInt replay check.mjs, commit 46f9714aa669a668cf0003b34307d2a4af2f2066, blob bb4ec81456d9906b60f0fd21dc34920d14829685, read back byte-exact. Executed twice with identical output:
{"chains":2657,"chainCongruences":5536,"chainLowerBounds":4177,"targetedDrops":257,"independentCongruences":2000,"componentGaps":765,"exactProducts":2500,"sourceRows":15,"sourcePrefixes":11,"knownUPN":5,"bootstrapSteps":4,"outsideCaps":2,"marginChecks":6}
Includes synthetic nested d=13, Q=2^k+13, h=(k-3,1,3), 64<=k<=320, with real decrease d2<d1/2, not asserted prime labels. Five known unitary perfect examples are outside assigned H2, 2 have repeated odd base. All finite checks are arithmetic regression, not general proof or H2 witnesses. Earlier larger independent replay passed (12000 chains, 24085 congruences, 16555 lower-bound controls, 10000 independent identities, 3002 gap controls); expanded rational-tail test timed out, not counted as passing; compact checker deliberately avoids enormous rational-denominator sums. Section 6 is proved analytically, not claimed numerically certified by that timed-out test. Local Lean/Lake unavailable; no new Lean compilation/kernel/axiom/official checker result, no active module added. At start ResearchVerification.lean had 135 Erdos imports; FrontierRankGapArithmetic.lean read at blob 3ed86e718b733781065c510c2004e8912eb580d5; no push workflow run returned for exact start commit. Historical accepted reduction not substituted for verification of new work. No worldwide novelty claim or completion percentage.

Public references: https://lefttosolve.com/p/Erdos1052.erdos_1052 ; https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2 ; https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R3.H1 ; https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R3.H2 ; https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 ; https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H1 ; https://github.com/lefttosolve2/open-math-agents/pull/169273 ; https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf (Graham 1989, path estimates and squarefree classification).
