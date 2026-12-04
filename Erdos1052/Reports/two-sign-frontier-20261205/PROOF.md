# Erdős 1052 — mixed unit-sign frontiers, all-precision packet budgets and two-type protected-core growth

2026-12-05 JST. M = mathematical argument; C = actually executed finite arithmetic regressions; P = candidate arithmetic Lean helpers; O = original H2 remains open.

## 1. Domain and provenance

Exact FiveSupport balance E:
(2^a+1)(5^e+1) prod_(p in P)(p+1) = 2^(a+1) 5^e prod_(p in P)p,
with a,e>=1 and P a finite set of distinct ordinary primes other than 2,5. The original H2 has e>=41, 8 not dividing e, and other exponent filters; the paper arguments here require only E, except where 8 not dividing e is explicitly used. Unique ordinary-prime supply gives disjoint complete downward rooted forests D2,D5, with row
p_v+1 = 2^h_v 5^w_v prod_child p_c, h_v>=1,w_v>=0.
Write alpha=log_2 5, lambda=log_5 2, F(S)=prod_(v in S)(1+1/p_v).
As usual X=v5(2^a+1)+sum_D2 w=e-sum_D5 w, Y=sum_D5 h=a-sum_D2 h,
2^Y<5^X<2^(Y+1), X>=1 and F(P)<2.

Starting ledger 0310e2500f292b0fbed1d4b5b309319007abf49f (2222 lines), LEDGER_SOURCE 2af18641bc79b67323f67bc34727402349b5560e, VERIFICATION bcec3ec0a1c0ed584594f683baf2ca583a594cfb, exact H2 b4cacd7f1dd8fc29de375938c713eb77fdb3a623 checked. Target remains Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. Read recent protected-three-cut proof 2b7de5a76a7196d3b747275cb5f22d0920c51d4f and unsigned-packet-cover proof 47fea98078bfa3ef1c892f481de3eb9278b06d9c; checked targeted ledger entries for prior cumulative, signed, dyadic, unit-core, homogeneous-chain, internal-child and order constraints. Not a line-by-line reproof of all archival files, nor a literature-wide novelty claim. Public references https://www.erdosproblems.com/1052 and https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean continue to list the question as open. The negative-only cut recurrence and protected-three argument are inherited. New: choose both unit signs, derive binary budgets at every positive precision, bound near-+1 valuations and doubling runs by off-path cost, obtain exact parity at the mandatory 3-supplier, distinguish linear unit-height growth from doubling growth of larger heights, and strengthen weighted five-source budgets. No new analytic external theorem.

## 2. General two-sign truncation and norm

Take ANY complete finite forest of actual ordinary row equations, and any antichain A of cut vertices. Let U be the union of their complete subtrees, INCLUDING cuts, V its complement. Independently choose epsilon_i in {+1,-1} at each cut. Substitute epsilon_i there, evaluate
z_v=2^h_v 5^w_v prod_child z_c -1
at visible vertices, and put R=prod_root z. All evaluated values are nonzero odd integers. Write H_V,W_V,H_U,W_U for sums on the respective vertex sets. Let c_- count negative cuts, and nu count negative visible vertices with NO negative visible child.

As in the protected-three proof, select a negative visible child if one exists at a negative visible row; otherwise select a negative cut child, which exists by sign preservation at every row. Selected edges partition negative visible vertices into nu disjoint paths, ending at distinct negative cuts. Consequently nu<=c_-. On each such path negative magnitudes from the terminal unit grow at least by x->2x+1. The product of negative correction factors |z|/(|z|-1) on a path of length l is bounded by (2^(l+1)-1)/2^l<2. Positive corrections are z/(z+1)<=1. Multiplicative cancellation now gives
**|R|<=2^(H_V+nu)5^W_V**, sign(R)=(-1)^c_-.                  (N)
In particular if every cut is +1, nu=0.

Two useful strengthenings:
1. If the actual ordinary leaf 3 is visible, retain its correction 3/4. Then |R|<= (3/4)2^(H_V+nu)5^W_V and |R|>1. The latter follows because |R|=1 would force every visible root and recursively every visible vertex to be +1; a visible value -1 is impossible. This contradicts the retained 3.
2. Even without a retained 3, if |R|=3, the same factor 3/4 is available. Exactly one visible root has magnitude3 and all other root magnitudes are1. A +3 root supplies its positive correction 3/4. A -3 root satisfies multiplier=2 and all child magnitudes1; it has no negative visible child, so its negative path has length1, costs 3/2 instead of 2. In either case
**|R| <= (3/4)2^(H_V+nu)5^W_V when |R|=3.**                 (Nsmall)

These norm statements are true for the more general positive odd integer row models, not only prime trees.

## 3. Cumulative precision and exact dyadic coefficients

For beta in {2,5}, let b_v=h_v or w_v respectively. Write s_i^(beta)=sum of b over STRICT ancestors of cut i and
t_i^(beta)=s_i^(beta)+v_beta(p_i-epsilon_i).
Replacing cuts one by one, the difference at cut i acquires all strict-ancestor multipliers on its way to the root. Thus P0=prod actual roots satisfies
**P0=R mod beta^T whenever every t_i^(beta)>=T.**            (C)

For the exact dyadic expansion, put epsilon_i+x_i at each cut, using formal variables. Disjoint variable sets in child factors show that the integer root product is multiaffine, with every nonempty monomial coefficient nonzero. All constant coefficients are odd. For any nonempty set S of cuts, the coefficient a_S of prod_(i in S)x_i satisfies
v2(a_S)=sum_(v in union of strict ancestors of S) h_v.
This follows by induction: each ancestor involved supplies its multiplier exactly once; unselected child subtrees supply odd constants, and subtracting 1 affects only the constant term. At actual x_i=p_i-epsilon_i, add sum_i v2(p_i-epsilon_i) to obtain the EXACT valuation of that term. If t_i=t_i^(2), D=min t_i, m=#{i:t_i=D}, then
P0-R=2^D*m mod 2^(D+1).
Every term of degree>=2 has larger valuation than any singleton term it includes because every difference is even. Thus odd m gives exact v2(P0-R)=D. For two or more cuts, the first-order approximation has precision at least min_(i!=j)(t_i+t_j-t_lca), where t_lca here denotes the inclusive sum of h at the common ancestors, zero across different roots. The same induction as the prior negative-only expansion applies; this new formula includes both signs. Do NOT assert exact five-adic coefficient valuations, as odd constants may have factors5.

## 4. Binary subsource budgets at EVERY positive precision

Assume 8 does not divide e. For any n|a with a/n odd and n>=6, take Q=2^n+1, a genuine divisor of the binary source, b=v5(Q), and its complete ordinary-root forest S. Put H=sum_S h, W=b+sum_S w. Exact cancellation gives Q F(S)=2^H5^W. The mandatory base closure of 5^e+1 is {3}, {13,7}, or {313,157,79}, according as v2(e)=0,1,2, with abundances 4/3,16/13,320/313. Hence F(S)<313/160. In particular
(313/160)(65/64)<2,
2^n<QF(S)<2^(n+1), and **n=H+floor(alpha W)**.

Choose any signed antichain as above and any integer 1<=T<=n with all t_i^(2)>=T. If b=0, require that the actual leaf3 and its ancestors in S be retained. Such a 3 exists: if n odd it is a true root, and if n even and b=0 then 4|n, Q=2 mod3 and some true ordinary root supplies3. Unique capacity at3 forces that supplier to be unique. (For n even and b=0, its h=1.) If b>0, no protected-3 restriction is necessary. By (C),
R'=5^b R=1 mod2^T, and R' is never1 by either the protected leaf or the direct 5 factor.

The norm yields
|R'| 2^(H_U-nu)5^W_U <= kappa QF(S),
where kappa=3/4 if the protected leaf3 is visible or |R|=3, otherwise kappa=1. Here W_U counts only hidden ordinary charge. H_U>=|A|>=c_->=nu.

We now remove the old small-precision restrictions completely. It suffices to prove
kappa F(S)(1+2^-n)/( |R'|/2^T ) < 2.                        (E1)
If R'>0, it is at least 2^T+1, so the ratio is <=F(S)<2 since T<=n.
If R'<0 and b=0, |R'|>1; for T=1 it is at least3 and the positive-case estimate works. For T>=2, use kappa=3/4, |R'|>=2^T-1 and
(3/4)(313/160)(65/64)/(1-1/4)<2.
If R'<0 and b>0, write |R'|=j*2^T-1, integer j>=1.
If j>=2, bound the ratio by (313/160)(65/64)/(2-1/2)<2.
If j=1, 5 divides 2^T-1, so 4|T. For T>=8, use
(313/160)(65/64)/(1-1/256)<2.
The sole smaller case is T=4, |R'|=15. Then b=1 and R=-3. Apply (Nsmall) and the ratio bound (3/4)(313/160)(65/64)/(1-1/16)<2.
This exhausts signs, including T=1. Combining with (E1),
**T+H_U-nu+floor(alpha W_U)<=n.**                           (B)

No cutoff T>=4 or T>=7 remains. The assumptions n>=6, 8 not dividing e, and protected3 when b=0 are retained; no proof for arbitrary e with 8|e or n<6 claimed. One may use the exact ratio instead for further strict cases.

### 4.1 Rank of the two-sided valuations

For each cut i, put d_i=v2(p_i-epsilon_i). Exact cancellation of its own subtree gives
H_i+alpha W_i=log_2(p_i F_i)>=log_2(p_i+1)>=d_i
when epsilon_i=-1; the same holds for epsilon_i=+1 since p_i-1>=2^d_i. Disjointness of cut subtrees, integrality of d_i, and nu<=c_- give
**T+sum_(i in A) d_i-c_-<=n.**                              (R)
In particular if r incomparable cut vertices all have d_i>=T, then (r+1)T-c_-<=n. All-positive cuts cost no unit penalty and give (r+1)T<=n. This bounds near-+1 ranks, not just near--1 heights. All cuts must preserve the protected set when required.

### 4.2 Exact off-path bound, including doubling runs

Take a SINGLE cut vertex v allowed by the preceding hypotheses. Let H_I sum dyadic heights of vertices incomparable with v in S. For the singleton sign epsilon put d=v2(p_v-epsilon), s=sum h over strict ancestors, T=s+d. The subtree mass gives d<=H_U+alpha W_U; hence T<=H+alpha W<n+1, and T is an integer, so T<=n. Also T>=1. The identity s+H_U+H_I=H and (B) yield
**d<=H_I+nu+floor(alpha W)-floor(alpha W_U).**              (OP)
For the positive sign nu=0, hence
**v2(p_v-1)<=H_I+ceil(alpha(W-W_U)).**                      (OP+)
The right side counts actual off-subtree five expenditure (including ancestors and the direct source factor) and incomparable binary charge, not the heights of strict ancestors.

Suppose v is the top of a chain of l>=1 genuine pure unary multiplier-two rows, i.e. p_(j+1)=2p_j-1 from bottom to top, with no assumption on the bottom subtree or starting prime size. Then p_v-1=2^l(p_bottom-1), so d>=l+1, and p_v has h=1. Applying the positive cut:
**l+1<=H_I+floor(alpha W)-floor(alpha W_U).**                (RUN)
This upper bound on the length of a doubling run is independent of its starting prime and the height sum of its own ancestors. Earlier multiplier-word obstructions bound runs via the actual bottom prime; (RUN) instead uses the complement's exact transfer budget. No uniform bound on the complement is proved.

## 5. Exact parity at the mandatory 3-supplier

In the high-dyadic branch a=2^k u, k>=3, u odd, the base packet Q_b=2^(2^k)+1 is 2 mod3, coprime5, and divides the actual source. It has the unique ordinary root p0=2 mod3 supplying the actual leaf3. By ord_p0(2)=2^(k+1), p0=1 mod8 and quadratic reciprocity for2, the order divides (p0-1)/2. Hence p0=1 mod2^K, K=k+2, h0=1. Let w0=v5(p0+1) and q_i be its OTHER immediate ordinary children.
(p0+1)/2=3*5^w0 prod_i q_i=1 mod2^(K-1).
Choose epsilon_i so q_i=epsilon_i mod4, and s(q_i)=epsilon_i q_i=1 mod4. Mod4 the product of signs is -1. Therefore
3*5^w0 prod_i s(q_i)=-1 mod2^(K-1).                        (P)

Set d_i=v2(s(q_i)-1)=max(v2(q_i-1),v2(q_i+1))>=2.
Reducing (P) modulo8, if w0 even the normalized product is5 mod8, if w0 odd it is1 mod8. Thus
**#{i:d_i=2} is odd for even w0 and even for odd w0.**       (P2)
More generally D=v2(3*5^w0+1). When D<K-1, v2(prod s(q_i)-1)=D, so min_i d_i<=D; if all d_i>=D then the number equal to D is odd. No sign or depth assumptions on other descendants.

For actual E, 3 has unique supply at p0, so q_i and their ordinary children are 1 mod3 (none can be 3 or p0). The row implies h_i+w_i odd. For d_i=2 there are exactly two possibilities:
- h_i=2, q_i=3 mod8, necessarily positive odd w_i.
- h_i=1, q_i=5 mod8, w_i even. Then (q_i+1)/2=3 mod4 and 5^w_i=1 mod4, so q_i has an ODD number of children with h>=2. In particular it is internal; if those children are pure then their h>=3.
For even root charge w0 at least one of these two possibilities must occur. This is a structural requirement at depth1 or2, without restricting other depths, numbers of children, or X. In the entirely pure local tree it forces a depth-one h1 internal vertex and a depth-two vertex of height at least3. It does not assert every root is charged.

## 6. Two-type protected-core exposure; linear cost for h=1

Use the actual p0 tree of Section5, K=k+2. For each unprotected vertex v (everything except p0 and3) choose epsilon_v so p_v=epsilon_v mod4, and set
d_v=max(v2(p_v-1),v2(p_v+1)), t_v=s_v^(2)+d_v.
Starting with {p0,3} visible, expose every reachable vertex with t_v<K, stopping a branch at its first t_v>=K. This is an ancestor-closed finite core V*. It is contained in the old core formed with s_v+h_v<K, since d_v>=h_v. Define A to count its exposed nonprotected vertices with h=1, B to count those with h>=2. Let W0 be total actual five charge of the p0 tree and y0=floor(alpha W0). Then
**K <= (y0+4+2A)*2^B.**                                    (CORE)

Proof: consider any intermediate ancestor-closed visible core V containing p0 and3, with the chosen unit signs on its immediate frontier. Truncated root z is -1 mod3, hence z!=1. Let m=|V|, H_V=sum h, G=H_V+m-1+y0. The protected norm gives
|z-1| <= (3/4)2^(H_V+nu)5^W_V +1 <=2^(H_V+nu)5^W_V
since H_V>=3. Thus v2(z-1)<=G. If K>G, there is a frontier vertex v with t_v<=v2(z-1)<=G<K, otherwise cumulative precision forces z=p0 mod2^(d+1), where d=v2(z-1), impossible. (If frontier empty, z=p0 and K<=d, also impossible.) Expose this v, which is in V*. If h_v=1, then G_new=G+2. If h_v>=2, then s_v>=1 and h_v<=d_v<=G-1, so G_new<=2G. Initial G=y0+4. With a unit-height and b larger-height exposures already performed, induction gives
G <= (y0+4+2a)*2^b.
Unit growth adds2<=2*2^b, larger-height growth doubles. If K exceeds the right side of (CORE), one may repeatedly expose a new reachable vertex after all A+B have been exhausted, impossible. This proves (CORE).

At bounded actual X (W0<=X) and bounded B, A must grow at least linearly in k if k is unbounded. Equivalently
A >= max(0,ceil((K*2^(-B)-y0-4)/2)).
If a class has W0<=X0,A<=A0,B<=B0, then
k <= (floor(alpha X0)+4+2A0)*2^B0-2.
Unlike the previous core cardinality estimate, unit-height exposures do NOT appear in an exponent; also a near-+1 subtree of large valuation can be removed before its old h=1 cutoff. No proof of a uniform bound on A,B,X, or odd part of a.

## 7. Five-source mixed-sign weighted budgets

Take full D5, H=sum h=Y, W=sum w=e-X, lambda=log_5 2. From E, lambda H<X and
2^(H+1)5^W=(5^e+1)F(D5)<2*5^e.
For arbitrary signs at an antichain, assume cumulative FIVE precision t_i^(5)>=T, 1<=T<=e. Then 2R=1 mod5^T. As R is odd, j=(2R-1)/5^T is 1 mod4. Let L=H_U-nu>=0.
The norm yields
|2R|2^L5^W_U<2*5^e.
If R>0, j>=1 and |2R|>=5^T+1. If R<0, j<=-3 and |2R|>=3*5^T-1>=(14/5)*5^T. Consequently
**T+W_U+lambda L < e+lambda** for R>0;
**T+W_U+lambda L < e-log_5(7/5)** for R<0.
Equivalently the integer extra deficit e-T-W_U is at least
1+floor(lambda(L-1)) for R>0, and
1+floor(lambda L+log_5(7/5)) for R<0.                         (F)
This retains the FULL hidden dyadic penalty, not only the old test for strictness. Nonempty all-positive cuts have L=H_U>=1, so T+W_U<=e-1.

For a singleton +1 cut v, put d=v5(p_v-1), s=sum strict-ancestor w, W_I=sum w at incomparable vertices. If s+d>=1, then s+d<=e: indeed d<=W_U+lambda H_U, so s+d<=W+lambda H<e. Using T=s+d and W=s+W_U+W_I gives
**v5(p_v-1)+lambda H_U < X+W_I+lambda.**                    (F+)
In particular if W_I=0, d<=X-1 since H_U>=1, and more dyadic subtree cost further tightens it. This is the near-+1 analogue of previous five-charge ancestor bounds, and applies even when w_v=0. If all signed cuts are positive and each v5(p_i-1)>=T, subtree masses and the positive weighted inequality give T+sum_i v5(p_i-1)<=e. No assertion of a favorable X or incomparable charge bound for all solutions.

## 8. Executed controls, formal status, and limits

Primary audit.mjs, commit 754db0916891a5e085440dd88f2af6442d8107a4, exact readback blob ea136eab3a2ee818170255d3c0733c7bd48f29c3; verification.json commit 1c78361f03101b671ec814d74f7b842734b7b632, blob 340ebde749e905be9639f50fe24280c2289da7cd. Actual two identical runs: 520 synthetic forests, 3335 refined signed norms (1095 mixed,886 positive,1354 negative),1553 protected cuts,2698 nu<|cuts|,7159 exact coefficient valuations,1811 minimum parity,818 pair precision,6056 cumulative congruences; 3 small accepted binary local closures/32 packet and rank checks,3 local five closures/8 cuts; 145 constructed high-precision protected roots,780 unit-height exposure steps,145 core bounds,145 direct parity checks. In this primary fixture set single-cut rank refinements, larger-height exposure, and strict core shrink produced no qualifying witnesses; these zero counts are deliberately retained, not reported as positive cases.

Independent independent.mjs, commit 71f895e47643539b9d0ab5e7b94b96a9928b8df4, blob c17a41a43fbcd1e5f1c2c71cc1e4a9724f6436e7; independent.json commit 7c1a2439c14afa488c49a89025468fe6c40f2e30, blob e8b2b880ad836c3bdcdc1d9bf33f7f3428cfbebf. Actual two identical runs: 4 completed small binary local source closures with exhaustive visible-prefix/sign configurations under the stated filters,276 signed configurations,565 precisions including533 below the old cutoff,565 signed rank inequalities,36 single cuts (18 positive),4 doubling-run inequalities. 28 magnitude-three norm checks,3 small exceptional R'=-15/T4 cases. 3 local five-source closures,4 configurations with positive precision/8 precision checks,1 strict; no qualifying singleton positive five-source cut in this sample. Genuine local prime-tree search through 60000, roots 1 mod16 and 2 mod3 with distinct complete descendants and direct3:20 retained,15 even root-charge trees,8 height2 mixed child occurrences,7 height1 internal child occurrences (all those7 have own w=0). These roots are not asserted to divide the actual binary source in H2. Independent synthetic mixed-height fixtures:81 high-precision protected roots,77 larger-height and434 unit-height exposure steps,81 strict shrink of signed vs old cutoff cores. This specifically covers cases not hit in primary fixtures. Both code files and both outputs fetched again. Exact arithmetic, not universal proof by testing. No new unitary perfect number or H2 witness.

Reproduce from directory:
node audit.mjs > /tmp/two-sign-audit.json
cmp verification.json /tmp/two-sign-audit.json
node independent.mjs > /tmp/two-sign-independent.json
cmp independent.json /tmp/two-sign-independent.json

Arithmetic-only Lean candidates ResearchVerification/Erdos1052/TwoSignFrontierArithmetic.lean, commit 63a9d0c6293b365c37bc00299ab599a2f37e583d, exact readback blob d37209bd5e24c6716d57ee7c1f9e4aa40f73b93d, active import b9c640084d3eca45e18c3bd050662857281f2fd8, root blob a6f55dfe651c96b5106d8667fb854a9651a43efb. Four lemmas: off-path cancellation, two growth operations, rational constants. These do NOT formalize the forest theorem; no new kernel acceptance before exact CI evidence. Prior corrected ProtectedThreeCutArithmetic run47352170281 independently queried completed success on exact SHA64d7b6143fb6a43239bf81b39443b2df67c3e113, previous three arithmetic helpers only.

O. No absolute upper bound on a,e,X,k,A,B, incomparable charge, or all roots. The two-sign approach removes the previous positive precision cutoffs and improves actual local structure constraints; it still permits cores and off-path costs growing. The odd-part and unbounded-X regimes remain unresolved. Original H2/#1052 OPEN. No official assignment, lease, beat/note, submission or old-repository changes. Only shared open-math-research main used for writes.
