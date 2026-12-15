# Rectangular H3: sender-only rank exclusion, exact basic radial gate for width >=3, and an unbounded a=6 band

2026-12-15 JST. Partial paper proof, not unrestricted H3. Continues h3_unmarked_graph/PROOF.md (unmarked groups), h3_odd_bridge/PROOF.md (clean two-target parity bridge), h3_heterogeneous/PROOF.md (exact local column count and routing). New result: for arbitrarily many external disjoint bidirectional pair groups one no longer needs min rank d+2 on all nonzero component combinations. It suffices to exclude ranks <=d+1 from the sender form alone using the mandatory pair crossings themselves. For d>=3 the radial gate can be exactly the original pure-packet incidence gate R0 >= (d-1)(a+b-d); d=2 retains the +1. The equality case uses normality and nondegeneracy of a generic determinantal section cut by actual decomposable linear forms. The exclusion is proved by a separate incidence argument on actual generic radial factors, not assumed as a property of the final unknown F. The same improvement works for clean odd bridges. Explicit original H3 family (6,b,2b-2) for EVERY integer b>=10, including odd b and genuine rounded budgets. Previous all-component min-rank gate fails for ALL members. No assertion of all-history novelty, exhaustive archival/precedent review, Lean check, GitHub mutation, or unrestricted proof.

## 1. Definitions and retained local facts

Original H3: 4<=a<=b<c<(a-1)(b-1), L=a+b-2, n=ceil(abc/(L+c)), E=ab-n. Need n actual rank-one triples spanning full tangent space with factors in bounded integer grid 0,...,2abc. A complex full-rank minor of degree <=2abc ensures that grid by iterated univariate root bounds.

For local packets retain R generic actual radial labels, E=ab-R>=L. W annihilates these radial pairs. K_i is the subspace of W annihilating all x_i times second axis and all first axis times y_i. For S of size s<=a,
    dim D_S=dim intersection_(i in S) K_i=[E-sL+s(s-1)]_+.
A width-d packet has sender size s>=1, receivers of sizes t_j>=1 for j=1,...,d-1; M=s+sum t_j. Its component tuple (H_0=F,H_1,...,H_(d-1)) lies in W^d, F in D_S and H_j-lambda_ji F in K_i for each receiver i with distinct weights within the receiver. Each external bidirectional pair (i,k) imposes F(x_i,y_k)=F(x_k,y_i)=0. We treat g disjoint external unordered pairs, all outside own labels, so N=2g crossing rows.

Retained facts (see prior_graph_PROOF.md, prior_unmarked_PROOF.md and prior_bridge_PROOF.md packaged with this note):
* Pure owner gate: d<=a, M<=b, a>=s+2 max t_j for d>=3; d=2 only s+t_1<=a; d=1 s<=a. E<=t_j L-t_j(t_j-1) every j. When R >= (d-1)(a+b-d) for d>=2, the only nonzero pure-packet tuples have full component rank d (retained lower-rank exclusion). Width 1 has no such exclusion problem.
* Normalize second vectors only on the M owners and, optionally, U0 marked extra labels, M+U0<=b. Marked graph rows satisfy per-column per-component pivot count in the retained exact graph lemma. After marked constraints and radial tests on marked labels, dimensions equal d(ab-M-U0)-ML+s(s-1)-N0. Here N0 is the count of marked graph crossings. This column formula can also be used just for pure owners. Remaining freely variable actual radial labels each impose at least d constraints in the incidence count on full-component spans satisfying the standard intrinsic rank-stratum bound.
* For generic R0 radial pairs and rank-r bilinear forms in their common annihilator W0,
    dim P(W0_rank_r)<= r(a+b-r)-R0-1.
  Indeed fixed projective form rank r has dimension r(a+b-r)-1 and each actual radial label costs 1. Empty rank-r strata are allowed. Previous minimum-rank sufficient gate for all nonzero W0 forms of rank >=d+2 is R0>=(d+1)(a+b-d-1). The new proof does NOT require it.

## 2. Stronger diagonal codimension via ONE high-rank sender

Fix a d-dimensional space V of bilinear forms such that, for every nonempty rank-r projective stratum in V,
    dim P(V_rank_r)<=r-2.                              (1)
For x in first factor, let k(x)=d-rank(V -> B*, H -> H(x,-)) be the diagonal evaluation nullity. Then each stratum k(x)=k>0 has codimension at least k+1 in C^a.

Proof: incidence of [H] in P(V) with x in its left radical has dimension <=a-2, by rank stratification using (1) and dim radical a-r. Fiber over x with k>0 is exactly P^{k-1}, so stratum dimension <=a-2-(k-1)=a-k-1. QED.

Here is a generic radial way to get (1) without a min-rank-d+2 condition on all nonzero members. Suppose V<=W0, and there is ONE F in V of rank >=d+2. Assume the gate
    R0 >= (d-1)(a+b-d)+1.                             (A)
For r<=d-1 the generic W0 stratum bound gives dimension <=r-2, because
    R0 >= r(a+b-r-1)+1
by monotonicity of the quadratic on r<=d-1<=a-1. For r=d, rank<=d is closed and proper in P(V) because of F, so dimension <=d-2=r-2. For r>=d+1 use dim P(V)<=d-1<=r-2. Thus (1) holds. It is important that one *known high-rank member* removes the need to exclude all the rank-d matrices from W, or to obtain the rank-d stratum bound from R0 alone.

### 2.1. Remove the extra +1 for every width d>=3

**Theorem.** If d>=3, V<=W0 has dimension d and contains F of rank >=d+2, then the basic gate R0 >= (d-1)(a+b-d) suffices for (1). In particular (A) throughout this manuscript means this basic gate for d>=3 and the original +1 for d=2.

Only equality and the rank r=d-1 stratum require a new argument. Write r=d-1>=2, R0=r(a+b-r-1). Let X_r be the projective determinantal variety of a x b matrices of rank <=r, in P^{ab-1}. Its dimension is D=r(a+b-r)-1, and its homogeneous coordinate ring is the generic determinantal ring, a Cohen--Macaulay domain with defining ideal generated by (r+1)-minors (Hochster--Eagon; Bruns--Vetter, Determinantal Rings). Let Y be its scheme-theoretic cut by the R0 actual radial evaluation linear forms. For independently generic actual factor pairs:

1. **Expected dimension and Cohen--Macaulayness.** The rank-stratified scalar incidence argument gives dim Y <= D-R0=r-1, including all lower rank strata. Every component has dimension at least D-R0 by the projective dimension theorem; Y is nonempty since D>=R0. Thus the R0 homogeneous degree-one equations have height R0 in the determinantal ring. They form a regular sequence in the graded Cohen--Macaulay ring (extend to a homogeneous system of parameters at the irrelevant maximal ideal). The quotient B is Cohen--Macaulay of dimension r>=2. In particular depth at the irrelevant ideal >=2, Proj B=Y is S2, and the ideal is saturated. The standard local cohomology exact sequence identifies B_0 with H^0(Y,O_Y), hence H^0(Y,O_Y)=C and Y is connected.

2. **Regularity in codimension one.** The rank-r open stratum of X_r is smooth, and in the incidence over the full affine actual-factor parameter space each equation F(x_i,y_i)=0 has nonzero derivative in its own (x_i,y_i) block except if both factors belong to the respective radicals of F. At fixed rank r the incidence locus with such a bad pair has codimension an additional 2r-1 compared with an ordinary scalar radial hypersurface. Thus its generic fiber dimension is at most r-1-(2r-1)=-r, so no bad pair occurs in a generic fiber. On the remaining open incidence all derivatives in disjoint parameter blocks are independent, giving a smooth source. Generic smoothness over C, followed by omission of nondominating components, gives a smooth fiber on this open for generic parameters. (The theorem applies to the whole smooth source after restricting to a dense open of the smooth target, not just one point on a fiber.) The rank <=r-1 locus has dimension at most (r-1)(a+b-r+1)-1-R0, so its codimension in the equidimensional Y is at least a+b-2r+1 >=3. Here a,b>=r+3 follows from the assumed high-rank F. Consequently Y is R1. Serre's R1+S2 criterion makes Y normal, in particular reduced. A connected Noetherian normal scheme is irreducible.

3. **Nondegeneracy.** The quotient B has degree-one relations exactly the imposed linear forms, since the original determinantal ideal is generated in degree r+1>1. The equality of its degree-one space with H^0(Y,O_Y(1)) follows from depth>=2. Reducedness then implies that the underlying Y spans P(W0). The actual radial linear forms are generically independent (specialize to distinct coordinate products). Therefore dim W0=ab-R0=(a-r)(b-r)+r>r+1=d, using a,b>=r+3. P(V) is a proper linear subspace of P(W0). Since Y is irreducible and spans P(W0), Y is not contained in P(V). Its intersection with P(V) has dimension at most dim Y-1=r-2. This proves (1) also at rank r=d-1.

All lower ranks q<=r-1 already satisfy R0>=q(a+b-q-1)+1: the difference between the consecutive values at r and r-1 is a+b-2r>=1, and the quadratic increases on the relevant range. Rank d is a proper closed stratum in P(V) because F has rank >=d+2; ranks >=d+1 require no additional argument. QED.

This proof uses genuine generic decomposable linear forms throughout; it does not apply unrestricted Bertini to a family that is not itself the entire linear system. The regular-sequence argument uses a field of characteristic zero and r>=2, and makes no assertion of the corresponding improvement for d=2 (a zero-dimensional determinantal section need not be irreducible).

References: Bruns--Vetter, Determinantal Rings (Springer LNM 1327, 1988), https://doi.org/10.1007/BFb0080378 ; generic smoothness in characteristic zero: Hartshorne, Algebraic Geometry, III Corollary 10.7; Serre normality criterion: Stacks Project https://stacks.math.columbia.edu/tag/031S ; local cohomology and the Proj section module: standard graded local-cohomology exact sequence (e.g. Bruns--Herzog, Cohen--Macaulay Rings, chapter 3).

## 3. A bidirectional pair costs exactly its full number of equations

Fix V of dimension d satisfying (1), and a particular form F in V with rank >=d+2. For two freely variable pairs (x_1,y_1),(x_2,y_2) impose
    H(x_i,y_i)=0 for all H in V, i=1,2,
    F(x_1,y_2)=F(x_2,y_1)=0.
The joint zero locus has codimension >=2d+2 in the actual factor-pair space. No assumption of minimum rank d+2 on other H in V.

Proof: for x_i put k_i=k(x_i). The linear tests on y_i have rank d-k_i+1-delta_i where delta_i is 1 if F(x_other,-) belongs to V(x_i,-), else 0. Thus it suffices on each x-stratum to pay codimension >=k_1+k_2+delta_1+delta_2. Use Section 2:
* If both k_i>0, the independent product of diagonal deficient strata has codimension >=k_1+k_2+2, sufficient.
* If precisely one k_i=k>0 and delta_1+delta_2<=1, its diagonal stratum costs >=k+1, sufficient. If delta_1=delta_2=1, choose the deficient vertex i. For fixed x_i the condition F(x_other,-) in the (d-k)-dimensional subspace V(x_i,-) cuts the other first factor by at least rank F-(d-k)>=2+k. With the deficient diagonal-stratum cost already obtained, this pays at least k+2 as required. The added condition remains a true constraint for each x_i regardless of any other restrictions.
* If both k_i=0 and any delta_i=1, fix its x_i; the other first factor satisfies the same F-preimage condition of codimension >=rank F-d>=2, paying both possible losses. If neither delta is 1 there is nothing to charge.
Then add the conditional dimension of y_1,y_2. This proves the exact required codimension bound. The rows are actual shared-pair evaluations, not generic independent functionals. QED.

For ordinary unmarked radial labels with no crossing, (1) even gives more than the usual diagonal deficiency compensation k, hence a freely variable radial pair annihilating V costs at least d.

## 4. The graph itself excludes low rank from the sender

To avoid postulating F's rank, use its mandatory sender arms and g pair crossings as follows. Retain R0 genuinely generic radial labels, including s full sender labels and all g disjoint pairs outside sender. Quotient both first and second factor spaces by the s-dimensional independent sender spans. Put A=a-s, B=b-s. All remaining R0-s radial projections are independently generic on the quotient (conditional on sender factors). Every F in D_S satisfying the pair crossings is a matrix on A x B vanishing on all these radial products and on both crosses in each pair.

At fixed nonzero rank r, the codimension of a full 2x2 rectangle on two independently variable pairs is at least
    C(r)=min_{0<=j<=min(2,r)} ((2-j)(r-j)+2j)
        =2+min(r-1,2).
Indeed the span rank j of the two evaluated first vectors in the rank-r image costs (2-j)(r-j); each of the two second vectors must then lie in its annihilator, adding j each. Therefore a fixed rank-r form satisfying the mandatory groups and the other R0-s-2g scalar radial equations costs at least R0-s+g min(r-1,2) in the actual factor-parameter incidence. Together with projective form dimension r(A+B-r)-1, this proves the following sender rank exclusion gate:
    R0-s+g min(r-1,2) >= r(A+B-r)
    for every integer 1<=r<=min(d+1,A,B).                (B)

When (B) holds, every NONZERO sender satisfying those graph rows generically has rank >=d+2. If d+2>A the inequalities may force the sender to be zero altogether; this possibility is consistent with the dimension theorem below rather than an existence assertion of such a high rank. In all applications here A>=d+2. This argument proves a nonempty generic condition on actual radial data including the pair groups, not a claim that graph rows are independent of the radial annihilator. Full pair groups in a marked part can optionally be included in g if disjoint and all impose both F crossings. Other marked graph edges may be ignored for this exclusion.

## 5. Exact width-d packet with refined gates (A),(B)

Assume the pure-packet size hypotheses of Section 1, receiver zero-kernel gate E<=t_j L-t_j(t_j-1), and M+2g<=R; only M owner second vectors need be marked. Suppose (A),(B) on R0=R. Then the actual packet relation space has exact dimension
    dim P=[dE-ML+s(s-1)-2g]_+.                          (2)
There is no bound M+2g<=b or min-rank-d+2 condition on W. For width d>=3 the radial gate is exactly the original pure-packet gate; only d=2 uses one more.

Proof: fix generic M owner factors, use retained marked column count. Lower bound by number of all remaining equations. For upper bound, pure lower-rank exclusion applies because (A) implies its standard radial gate; hence only full-rank tuples need counting. For solutions over a generic final actual factor set, Section 4 gives the mandatory high rank of F, because F is nonzero in a full-rank tuple. Restrict the variable form tuples to those with sender rank >=d+2 and component span satisfying intrinsic (1). The restriction holds for EVERY solution over that generic open: (A), the rank-stratum bound for the final W and the high-rank sender give (1) by Section 2. This allows imposing it BEFORE counting freely variable pairs for each fixed tuple; not circular even though mandatory pair rows helped produce the rank exclusion. By Section 3 each unmarked pair costs at least 2d+2 actual-factor dimensions and each remaining ordinary radial label costs d. The generic projective fiber dimension over actual factors is therefore at most
    d(ab-M)-ML+s(s-1)-1 -g(2d+2)-d(R-M-2g)
    =dE-ML+s(s-1)-2g-1.
Combine with lower bound to get (2). QED.

A hybrid marked part of arbitrary old graph rows can be included, provided its pivot gates hold, marking M+U0<=b and retaining enough radial labels. In the count replace initial dimension by d(ab-M-U0)-ML+s(s-1)-N0 and remaining row count appropriately. Sender rank exclusion uses disjoint full F pairs guaranteed in the old graph, at least the unmarked g pairs. Exact residual becomes [dE-ML+s(s-1)-N0-2g_unmarked]_+. The graph can also contain unmarked groups with other types if a separate legitimate incidence cost is supplied for them; no claim for arbitrary connected unmarked graphs here.

## 6. Odd bridge under refined radial/sender gates

Use the clean two-target bridge from the retained odd-bridge theorem. Each packet has one-dimensional residual using (2), with its ordinary full F pair groups outside the bridge labels. Retain bridge cleanliness alpha,beta,i,k and size gates s+3<=a, t_j+2<=a, M+3<=b, M+2g+3<=R. If a hybrid marked part is present replace M+3 by M+U0+3 and count all labels accordingly. Require (A),(B) on R0=R-1, not R. Keep original receiver gate E<=t_j L-t_j(t_j-1); it need not be strict.

Then the two residual lines are killed by the actual coupled crossing equations of the clean bridge.

Proof: as before retain R-1 generic actual labels and specialize i by x_i=x_alpha+delta v, y_i=y_beta+delta w. Divide the F radial at i by delta modulo the respective sender arm. The extra normalized limiting F equations are F_P(v,y_beta)=0 and F_Q(x_alpha,w)=0; all H_j,j>=1 have H_j(x_alpha,y_beta)=0. Desired tests are F_P(x_k,y_beta)=0 and F_Q(x_alpha,y_k)=0. The former retained lower-rank exclusion at the bridge (including boundary Section 6 of prior_bridge_PROOF.md) depended only on actual retained radials and special normalized equations, not on the extra minimum matrix rank of W, so it still forces full component rank for nonzero augmented limiting solutions. All retained ordinary pair groups have labels outside i, therefore (B) at R0=R-1 excludes low rank of F for these limiting tuples. Their component span satisfies (1) by (A) at R0=R-1. The previous bridge marked-column argument, marking only M owners (and optionally U0 graph labels), plus y_beta,y_k for P or y_alpha,y_k,w for Q, gives dimension d(ab-M-2)-ML+s(s-1)-(d+1) before the remaining ordinary graph groups/radials. The extra w coordinate is not a radial pair. Apply Section 3 cost 2d+2 to each unmarked pair, and diagonal cost d to remaining ordinary pairs. The bound on generic projective fiber dimension is
    d(ab-M-2)-ML+s(s-1)-(d+1)-g(2d+2)
        -d(R-1-M-2-2g)-1
    = dE-ML+s(s-1)-2g-2=-1.
Thus each desired test kills its augmented normalized limiting packet. Its pre-test residual dimension is exactly one by polynomial specialization and the generic one-dimensional residual. Both open conditions intersect on the common actual retained factor space. At delta=0 the two coupled equations become precisely the desired separate crossing tests, hence full-rank on both limiting residuals. Persisting minor and dominance give actual generic bridge full-rank. For the literal third-factor perturbation the donor's last-star vector points toward the sum of the two sender component axes; the normalized crossing rows are actual row consequences at nonzero epsilon. QED.

## 7. All b>=10: original H3 for (6,b,2b-2)

For EVERY integer b>=10 set
    a=6, c=2b-2, L=b+4, E=2b+6=2L-2, n=4b-6.
Original strict range holds (c>b, c<5(b-1)). Verify the original ceiling:
    n(L+c)-abc=2b-12, 0<=2b-12<L+c=3b+2.
Hence n is exactly ceil(abc/(L+c)); no owner overspending. Not a perfect budget, the rounding slack is explicitly accounted for.

Use two target packets P,Q each width 3, sender size 1, both receiver sizes 2; M=5. Each target demand is
    D=3E-5L=L-6=b-2.
The remaining c-6=2b-8 axes are width-1 donors with sender size 2. Each has zero residual E-2L+2=0 by D_S dimension, and can send exactly one pair (2 crossings). Total owners:
    2*5+2(c-6)=4b-6=n.
Thus all original n real radial labels are used as actual owners.

If b even use g=(b-2)/2 distinct donor pairs for each target. Total b-2<=2b-8 donors, others need not transfer. Their target residual under (2) is zero. If b odd use g=(b-3)/2 distinct ordinary donor pairs for each target and ONE other donor pair as clean odd bridge between P and Q. Each target has residual one after ordinary pairs. Total used donors is 2g+1=b-2<=2b-8. No graph uses the bridge donor, nor either target's own sender, and all clean conditions hold automatically. The unused donors have zero residual independently.

Verify quantitative gates for every b>=10, using R0=n for even b, R0=n-1 for odd b (then b>=11). Pure receiver gate is E=2L-2 exactly at its boundary; a>=s+2t=5, M+3=8<=b, s+3<=a,t+2<=a for any bridge. (A) requires R0>=2(b+3)+1=2b+7, valid since R0>=4b-7 and b>=10. (B) only ranks 1..4 on A=5,B=b-1. The bounds are
    R0-1 >= b+3                    (r=1),
    R0-1+g >= 2b+4                 (r=2),
    R0-1+2g >= 3b+3                (r=3),
    R0-1+2g >= 4b                  (r=4).
For even b, R0-1=4b-7 and 2g=b-2, hence last lhs=5b-9>=4b for b>=10. For odd b, R0-1=4b-8 and 2g=b-3, last lhs=5b-11>=4b for b>=11. All earlier inequalities immediate; e.g. r1 lhs>=4b-8>b+3, r2 lhs>=4b-8>=2b+4 at b>=10, r3 lhs>=5b-11>=3b+3. Every actual label capacity holds, using disjoint owners and distinct donor packets; M+2g+3<=R even for bridge. Hence the packet count kills both targets for even b; for odd b apply Section 6. Local and bridge opens simultaneously hold on the same original pair space, by irreducibility. The ordinary stars and last paired bridge are realized by literal third-factor perturbations as in the previous heterogeneous routing and odd-bridge construction. The full tangent rank follows, yielding the integer grid by Section 1. QED.

The earlier all-component min rank 5 sufficient gate would require R>=4(a+b-4)=4b+8, while actual R=4b-6, so fails for EVERY member of this family. Also M+U=5+2g=b+3 (even) or b+2 (odd), always greater than b. This is an actual symbolic application in the small-short-axis regime, even with both obstacles, not a claim that alternative earlier proofs have not covered it.

## 8. Scope

The result removes the extra radial gate for d>=3 and improves the all-component min-rank restriction for arbitrary d and any number of disjoint bidirectional sender pair groups, but still uses (A),(B), M<=b (or M+3<=b for clean bridges), lower-rank exclusion with receiver zero-kernel gate and a feasible graph layout. It does not imply that such a layout exists for all arbitrary H3 parameters. No complete proof. General connected graphs or arbitrary component-labelled groups do not automatically satisfy the refined pair theorem.

Sources reopened: official original H3 https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3 ; Friedland https://arxiv.org/abs/0805.3777 ; Abo--Ottaviani--Peterson https://arxiv.org/abs/math/0607191 . Relevant direct prior manuscripts packaged. No all-history novelty claim or exhaustive audit. No Lean validation or external repository changes.

## 9. Verification and limitations

The verification logs record 32 local a=6 width-3 profiles (12 positive residual, 20 zero; 30 exceed old marked column count; all 32 fail old global min-rank gate), 36 clean odd bridge seed/delta checks, and 1000 integer arithmetic instances. At exact basic radial equality, (a,b,d,R,s,g)=(9,32,5,144,1,28) with all receiver sizes 4 gives residual 1, and (10,40,6,220,1,34) with all receiver sizes 4 gives residual 4, each confirmed at two seeds. The near-basic +1 profiles likewise yielded residuals 4 and 5 in historical runs. In ten original H3 literal finite-epsilon cases b=10,11,12,13,14,15,18,21,30,41, the actual conormal matrix restricted by radial equations has rank cE (with direct dense checks for the first four; otherwise exact private-axis elimination). At b=41 the initial finite-field seed gave a singular private block; the second recorded seed succeeds. This is neither a proof of generic independence nor a counterexample to it: the symbolic characteristic-zero arguments, not any count of tests, are the paper proof. No Lean check was run.
