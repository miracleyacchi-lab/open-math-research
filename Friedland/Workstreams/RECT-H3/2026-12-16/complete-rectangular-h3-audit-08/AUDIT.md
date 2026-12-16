# Audit 08: braided receiver partial parking and independent interval replay

Target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3. Frozen integrated proof 406860f29b06ae98dba887dbedf753496ea0803d; BRAID.md, BRAID_WINDOW.md, braid_window.py at fc29f194675232a073a87817aef5ecbf99bffc40, all-first-axes-from-25; FIRST_GAP.md at 86a6ee8426471beec4089b22aa4eda229bd8e4aa. No change to any existing manuscript. Scope: the braid construction conditional on its frozen full-pivot and CUBEROOT inputs; not a certification of the entire dependency graph.

## Actual rows and counts
FIRST_GAP (1) follows by subtracting the middle arm at label v in direction y_j from the third arm at j in direction z_v, dividing by the full slope difference, then summing with coefficients w_j. With w in the kernel of the full projection the full component vanishes identically, so division by the partial parameter gives the joint residual row. This derivation does not require independent substitute projections.

For the epsilon limit in BRAID, at a core evaluation internal divided differences have scale epsilon^-3; all cross terms are O(epsilon^-1) or smaller. At parity the near term is the sole epsilon^-1 term, at A the core terms are order 1 on the kernel vectors with near coefficient zero. At a grouped far evaluation, set the coefficients of all other group labels to zero before division by epsilon for the complement; this gives d_i-w_h+1 independent core/parity combinations. For the internal unit restrictions, with j<v, numerator has leading rho^j E_alpha_j and denominator leading -rho^(w_h-v); hence the normalized limit is -E_alpha_j, and reversing j,v gives the same vector. The sum of the two directed contacts for each pair therefore has one color, and the attainable primary counts are all even integers from 0 to w_h(w_h-1): subset sums of 1,...,w_h-1 cover the entire integer interval, then multiply by 2. Minkowski sum of these even intervals gives the same property for all groups. Thus s_i+u_i is attained, including s_i odd. The parity row contributes u_i at B, so the total at B is (q_i+1)d_i-(s_i+u_i)+u_i=q_i d_i+r_i=y_i. The total at A is M_i d_i-y_i. All slope rescalings precede their corresponding limit. This checks the normalized row counts; no independent reproof of CUBEROOT or the earlier full-pivot rank theorem is claimed.

## New partial parking lemma (all admissible braid dimensions)
Fix receiver g, i=g-2, j=g-3, K=K_g. Keep the primary and secondary parity labels on a separate common slot, if needed. There are q_j+1 secondary satellite slots. Let o_s denote the primary overlay load at slot s (including ordinary labels). Then 0<=o_s<=K-d_j-1 by the group-size cap and sum_s o_s = W+s_i+u_i <= W+D+1. Every secondary satellite uses d_j+1 rows, including its ordinary row; put C_s=K-d_j-1-o_s. Assume p_j>=d_j. At slot s one can park up to
  C'_s=min(C_s,p_j-d_j)
ordinary labels from the remaining list of length nu=q_i+1-W+p_j, in any combination from the two donors.

Proof: remaining i labels are outside the active groups and thus outside their primary overlay coefficient supports. Remaining j labels are core coordinate labels. On deleting at most p_j-d_j core coordinates, at least d_j core coordinates remain; the full-spark kernel projection is injective there. Hence the secondary core/parity combination rows stay independent modulo the new ordinary coordinates. The internal satellite coordinates and satellite ordinary row are disjoint from the parked coordinates. The two donors' lists can be projected independently at this receiver by exactly the reverse-conditioning argument in BRAID section 2: varying Y_i modulo im Y_(g-1) keeps its kernel fixed; then varying Y_j modulo im Y_i keeps its kernel fixed. All rank opens intersect in the raw parameter space. Therefore any min(nu,sum C'_s) remaining labels can be parked, distributing distinct labels among these slots without duplicates. The unparked labels need only ceil(max(0,nu-sum C'_s)/K) fresh slots. The original core and freely variable outside-donor rows are unchanged. This is an actual row independence argument, not only a total capacity bound.

Uniform interval form: in the notation of BRAID_WINDOW section 3 let p=m-T-2 and assume p>=D. We have q_j+1>=W+1, p_j>=p, d_j<=D, K_g>=K and nu<=M+T-2W. Since min(A-o,h)>=min(A,h)-o for 0<=o<=A, the capacity sum is at least
  C=max(0,(W+1)*min(K-D-1,p-D)-(W+D+1)).
Consequently replace V by min(V,ceil(max(0,M+T-2W-C)/K)). If p<D use the old V. This permits partial parking even when the old all-or-nothing gate fails and also allows the smaller-core alternatives subject to their original hypotheses. The original all-parking certificate remains valid. Use the resulting V in both (3) and H=a-2+x-D-T-2-V. No extra assumption on a,b,c is introduced beyond the braid gate; this is not an unconditional H3 proof.

For the separate-slot smaller-core alternative, p_i>=d_i+1 ensures that the restricted kernel on the p_i-1 core coordinates other than the evaluation label is injective. Generic divided differences there are nonzero, and the ordinary coordinate is disjoint. Their d_i+1 independent coefficient vectors remain independent in a general K-space when d_i+1<=K. Give each core label its own third slot. The embedded alternative still depends on CUBEROOT and is not independently reproved here.

## Independent exact replay
C++17 integer-only replay (replay.cpp alongside this note). Binary searches for the quadratic endpoint and the minimum final group size replace integer square roots. Checked the two adjacent inequalities, group capacity, positive widths, recursive interval consecutivity and the final cursor. All arithmetic fits signed 64-bit on this bounded domain (a<=47,b<18800,t<=b; products in these gates are well below 2^63). No tensor rank samples were used. Interval count and coverage match the frozen Python script:
original pairs=327888 intervals=993694 triples=1332694830
 method=1 parking=0 count=337161
 method=1 parking=2 count=655759
 method=3 parking=0 count=774
partial pairs=327888 intervals=993595 triples=1332694830
 method=1 parking=0 count=329832
 method=1 parking=1 count=7321
 method=1 parking=2 count=655670
 method=3 parking=0 count=79
 method=3 parking=1 count=185
 method=3 parking=2 count=508

Methods 1,2,3 = full, separate, embedded. Parking 0,1,2 = no reduction, partial reduction of fresh-slot count, no fresh slots. The enhanced scan saves 99 intervals; 7506 accepted intervals use partial reduction. These are bounded arithmetic coverage counts conditional on the geometric lemmas, not 1.33 billion independent tangent rank computations. The frozen original ordered SHA256 was not independently reproduced (different replay output format). This audit does not verify the high-width analytic strip of BRAID_WINDOW section 2 or all HALL_WINDOW, SIX_GATES, CUBEROOT dependencies, CENTERED or UPPER47. Official H3 still open on its reduction page. No Lean work or official submission. Previous independent auxiliary-rank tally 1547/4304 unchanged.
