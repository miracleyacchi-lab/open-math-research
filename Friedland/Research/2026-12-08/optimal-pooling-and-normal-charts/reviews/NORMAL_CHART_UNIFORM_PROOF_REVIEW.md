# Independent review: actual root lifts and shared slots

2026-12-08 JST. Reviewer: separate uniform_proof research agent.

Reviewed source: /workspace/scratch/811277683bbe/normal_chart_agent/PROOF.md

SHA-256: a91ceb758f2faa782736148dac3189eafb0d224014526521538171a7a9d1a889

**Verdict:** the paper proof of Section 11 is correct under its stated hypotheses. I found no mathematical gap. This is an independent symbolic review, not a Lean verification or an assertion of literature priority. No additional random tests were used as a substitute for the argument.

## Exact result reviewed

For p,k>=1, w>=2, q>=w, and q-gcd(q,w)<=w(w-2), set d=p+q, dim B=k+w and t=dw-q. For generic fixed actual rank-one pairs spanning P and generic fixed y_*, the image dimension of the stated projected-normal rational Grassmannian map is exactly min(kw,pq).

## 1. Common actual basis and domain

Each product in (2) annihilates every displayed F_alpha. The q(w-1) first products are independent in the distinct e_alpha summands; the pw remaining products project to the standard basis in span(g_j) tensor W. The count is dw-q. Thus these are a genuine rank-one basis of the common annihilator, with precisely the required residual dimension q. Evaluation at y_* is diagonal and nonzero on the e_alpha, hence has rank q. Lifting the second factors into Y_0 does not change their independent quotient images.

## 2. Literal differential

For Y=graph(epsilon S), the lifted second factor f_i+a_ji projects to f_i-epsilon S a_ji. The differentiated annihilation equation is therefore F'_alpha(X_ji,f_i)=F_alpha(X_ji,S a_ji) with the stated sign. The unlifted first family has zero derivative evaluation.

The identity expressing g_j tensor y_* uses R_beta,j=-sum_i m_beta,j(f_i)/ell_beta,i f_i, and ell_beta(R_beta,j)=0 follows from m_beta,j(y_*)=0. Consequently the actual target coordinate is

    ell_alpha tensor sum_i n_i a_ji - m_alpha,j tensor sum_i a_ji.

This independently reproduces formula (8). The first factors X_ji and all long factors are held fixed while Y varies. Normalizing the moving normal basis at the e-coordinates is allowed by the invertible evaluation matrix; its only target-coordinate effect is nonzero row scaling. No independent abstract normal spaces are used.

## 3. Zero-sum lifts and simultaneous prescribed rows

For dim U_j<=w-1, construction (16) is surjective onto U_j and kills the all-ones vector. Since every chosen ell_alpha(1) is nonzero, formula (17) produces a preimage in ell_alpha^perp of any prescribed vector in U_j. Then m_i=ell_i n_i has coordinate sum zero and makes the literal differential exactly ell_alpha tensor v_alpha,j.

The free m-parameters are independently indexed by (alpha,j) even though ell is common across roots. The product-basis proof remains valid for every such choice. Therefore all requested derivative rows can be prescribed simultaneously in one actual configuration.

## 4. Slot estimate and independence

A root's interval of q cells starts at residue jq mod w, a multiple of g=gcd(q,w), hence at most w-g. Its occupied slot count is at most

    floor((q+w-g-1)/w)+1.

Condition (14) makes this at most w-1; this is exactly the dimension cap needed for the zero-sum lift construction. A truncated final root has no more slots. There are ceil(min(kw,pq)/w)<=k total occupied slots. Within any one slot, at most w consecutive cells occur, and their normal indices are distinct because q>=w. The single positive Vandermonde list makes those rows independent. Different slots are in independent W* tensor span(z_s) summands. Thus the total rank is exactly min(kw,pq).

The edge case w=2 satisfies (14) only at q=2, and the construction correctly uses one lift slot per root there. The numerical range table for w=3,4,5,6 agrees with the exact gcd inequality. Its last-strip characterization r|w follows because gcd(q,w)=gcd(r,w) there and r<=gcd(r,w) holds exactly when r divides w.

## 5. Generic fixed-pair quantifiers

The configuration proves simultaneous nonvanishing of the rank-one basis minors, the evaluation minor, and a differential minor on an actual factor/Grassmann chart. Clearing its nonzero chart denominators gives a polynomial numerator. At least one coefficient in the Grassmann-chart variables is a nonzero polynomial in the fixed pair factors and y_*. Therefore generic fixed factor tuples admit a nonempty open set of Y where the same rank holds. Characteristic zero identifies the generic differential rank with the image dimension. Source and target dimensions give the matching upper bound.

## Scope retained

This proves the projected-normal image theorem on the stated arithmetic region. It does not prove that all missing original tensor allocations meet those hypotheses, nor that the image theorem alone closes the assigned Friedland square parent. The known earlier shared-normal-chart proof was read for the interface; the new actual derivative and slot argument were checked directly from their definitions. This review does not assert independent reproof of the full historical corpus or geometric Lean verification.

