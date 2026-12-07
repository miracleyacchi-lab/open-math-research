# Independent audit of the dynamic-pole transfer and multiple-owner local core

Date: 2026-12-07 JST. This is an independent mathematical audit, not a Lean/kernel certificate. It records the proof steps that were re-derived and the precise remaining limits. No remote files were modified by this audit agent.

## Sources actually inspected

- `VERIFICATION.md`, blob `bcec3ec0a1c0ed584594f683baf2ca583a594cfb`.
- `RESEARCH_WORKFLOW.md`, blob `31654a76c02d8d9d5108cc31f32268eb530e61c2`.
- Relevant current `Friedland/LEDGER.md` entries for dynamic quotas, generic overmarked cores, and multiple-owner cores.
- `assigned-reduced-core-routing/PROOF.md`, blob `2c7d018ae23202e5d6be02c30803323007166caa`.
- `assigned-priority-lane-sharing/PROOF.md`, blob `e9df10c515e1987d3845534d65e74218d13e724b`.
- `assigned-dynamic-quota-sharing/PROOF.md`, blob `6d6179f538780ab6c632eba8535b19e8426d9bb6`, commit `276fefd2ca115629d590e0c1ccf7cdf8ddb7ad9d`.
- `generic-overmarked-core/PROOF.md`, blob `986f6f6f2534864c1a05ddc57bbb00d1d7f8047f`, commit `bba09f04959f029e98d537da5cb9c58ea7ddf8f3`.
- `multiple-owner-core/PROOF.md`, blob `dbe7e775d24f0f69eb5ba8d54841023d9f6cf643`, commit `ce6da1c6c3399ff01792e270b6095706440dc821`.

These paths are under `Friedland/Research/2026-12-07/` unless otherwise stated. The original assigned parent remains `Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2`; the audit does not replace it by an unaccepted child of PR169348.

## 1. Exact conormal reduction

Write the first factor as a direct sum of two-dimensional spaces A_i. In a pair i, its W pure triples have x_t=(1,tau_t), and long factors Y_t,Z_t forming bases of the pure subspaces, with their stated h-dimensional tails. All own slopes are distinct at actual nonzero parameters.

For a conormal F_i, the pure long-factor arms say that F_i(x_t,Y_t,Z_u)=0 and F_i(x_u,Y_t,Z_u)=0. For t different from u, x_t,x_u are independent, so the pair-valued entry F_i(-,Y_t,Z_u) is zero. The own first-factor arm kills the diagonal entry. Thus every pure-by-pure entry vanishes exactly. The remaining strips have the forms

    F_i(-,Y_t,v)=(-tau_t,1) phi_t(v),
    F_i(-,u,Z_t)=(-tau_t,1) psi_t(u).

The surviving h by h core restriction is a pair-valued bilinear form F_i. Express an external pure point in the i-basis as Y=sum a_t Y_t+U and Z=sum b_t Z_t+V. Its first-factor arms, including the directions in A_i, are exactly

    sum a_t(-tau_t,1)phi_t(V)
      + sum b_t(-tau_t,1)psi_t(U) + F_i(U,V) = 0.

They do not involve the external point's first-factor slope. This is why simultaneous collisions in other pairs do not invalidate a fixed pair's pure-strip solve.

The mixed first-factor arms impose F_i(y_l,z_l)=0 for every pair i and every label l. These equations are independent of the mixed first-factor amplitudes alpha_il. Mixed long-factor arms in core directions have no pure-tail correction: they are the sums of alpha_il F_i((1,lambda_il),u,z_l) or alpha_il F_i((1,lambda_il),y_l,v).

## 2. An actual invertible strip square

For one fixed pair and one block, specialize its own head matrices to identity and its own tails to zero. Choose every external head pair as (e_t,e_sigma(t)), for a fixed-point-free permutation sigma. Then each edge equation involves only phi_t and psi_sigma(t). Select h external labels with independent U-vectors and independent V-vectors. The two first-factor vectors (-tau_t,1) and (-tau_sigma(t),1) are independent. Their two scalar contractions first give all values of phi_t and psi_sigma(t) on the selected bases, and hence determine these covectors uniquely.

This proves that the strip determinant is a nonzero polynomial on the actual head/tail parameter space. It does not assert that the identity/derangement specialization works for all pairs simultaneously. The latter assertion is unnecessary: all the separate determinant opens lie in one irreducible actual parameter space and therefore have nonempty intersection.

For inactive slopes, scaling both U,V at the h basis labels by delta scales the solved strip covectors by delta: the right side is quadratic in the scaled tails while evaluation of a strip is linear in its tail. The extra labels are unscaled. In the delta limit their equations become the same eB rank-one evaluations on both scalar components. This is a direct specialization of actual equations.

## 3. Active local evaluation transfer

Put tau_t=theta+epsilon^q kappa_t and phi'_t=epsilon^q phi_t, psi'_t=epsilon^q psi_t. Contracting the exact strip equation in the two first-factor directions gives a coefficient matrix independent of epsilon and right sides proportional to

    -epsilon^q F_i((0,1),U,V),
     F_i((1,theta),U,V).

The same derangement gives an invertible regularized strip square. Its solution is linear in f=F_i(1,theta) and in epsilon^q times the other scalar component.

On each derangement edge, write E_j=f(U_j,V_j). At epsilon=0 the two strip values are opposite multiples of E_j/(kappa_sigma(t)-kappa_t). The denominator is nonzero and the same for every external label j on that edge. Retaining l owned mixed head labels requires phi' and psi' to annihilate the corresponding spans of marked vectors. For generic marks, these spans have dimension l when l<=h. Thus E must belong to each of two projected interpolation spaces of dimension h-l in a d-dimensional label space. Their annihilators H_V,H_U have e+l rows.

The crucial realizability check can be done explicitly. Write U_j=a_j U_j^0 and V_j=b_j V_j^0. Then E_j=a_j b_j E_j^0, and the two membership conditions become

    H_V diag(a_j) E^0=0,
    H_U diag(b_j) E^0=0.

Here H_V is computed from the unscaled projected V^0-vectors and H_U from the unscaled projected U^0-vectors. Choose a support S of e+l labels on which the first annihilator minor is invertible, and a disjoint support T of min(e+l,d-e-l) labels on which the second has full column rank. Set a_j=1 on S and delta elsewhere; set b_j=1 on T and delta elsewhere. In the delta limit the retained equations are equivalent to the evaluations E_j^0=0 on S union T. Their number is min(d,2e+2l).

The projected-basis/annihilator minors are nonzero on a generic open of the independent U^0,V^0 parameters. Any particular determinant using the selected rank-one evaluations and fixed core rows is another polynomial condition. When a coordinate construction, or the generic-rank lemma below, witnesses that determinant as nonzero, the two opens intersect. Consequently one may perturb from its convenient coordinate evaluation witness to the needed basis opens and then lift delta to a nonzero value. The argument does not require exact coordinate kernels to persist at nonzero delta.

This step is valid for l=0, provided 2e<=d in the balanced menu. It is also valid for generic total mark count k>h as long as every retained block count l is at most h.

## 4. One-parameter dynamic ownership

The lower envelope construction realizes count vectors by successive intervals. At an adjacent interval boundary L-1/2 between positive-count pairs i<j, take b_j-b_i=(j-i)(2L-1). Nonadjacent comparisons follow by adding adjacent differences; zero-count lines can be raised above the envelope. Unused terminal labels may be discarded.

Choose core intercepts b_i^core, and put

    p_il=C+b_i^core-2il,
    q_ib=D_b+b_i^core-b_ib.

C makes all p_il nonnegative; D_b makes q_ib larger than every relevant p_il. For actual amplitudes alpha_il=epsilon^p_il and actual block slopes tau_it=theta_ib+epsilon^q_ib kappa_it,

    p_il-q_ib=C-D_b+b_ib-2il.

Hence each retained mixed head row has a unique least exponent at its prescribed owner. In ordinary head coordinates, the mixed derivative also contains a core-tail correction; that correction has order epsilon^p_il. Since q_ib>p_il, it disappears after division by the least pole term. Corrections coming from the regularized strip solution likewise carry an extra epsilon^q_ib and disappear. Inactive contributions have nonnegative orders and disappear too.

The mixed core rows are normalized by the least p_il, giving independent prescribed core counts. The radial equations remain unchanged. The resulting limit is block diagonal by pairs. This last fact is essential: only now do separate per-pair rank witnesses imply a simultaneous global nonzero minor by intersection of opens. The proof makes no valid claim about simultaneous arbitrary residual subspaces in a coupled, unseparated matrix.

All matrix operations used here are invertible at nonzero epsilon. A nonzero minor of the normalized limit gives a nonzero rational minor before the limit. Its numerator is a nonzero polynomial in actual parameters; thus it remains nonzero for some nonzero epsilon and for actual distinct slopes.

## 5. Core recovery for diagonal marks

For z diagonal marks owned by a fixed pair, the number of unmarked cells incident to at least one owned index is C=z(2h-z-1), and the number incident to two distinct owned indices is D=z(z-1). At one incident index there is one scalar equation, with nonzero coefficients in both target scalar bases. At two incident indices there are two independent equations because the corresponding lambda values differ.

Let A' be the common surviving coordinate count, V=min(A',C), and residual scalar counts R0,R1. One can select a core minor of size

    g=min(min(R0,V)+min(R1,V), V+D).

Choose g selected scalar columns with intersection I=max(0,g-V) in the double-visible cells and otherwise disjoint visible cells. The inequalities imply I<=D and permit this selection. Extend the selected sets to the required residual scalar sets. The core submatrix on the selected columns has rank g; adding residual columns cannot decrease this row rank.

For balanced residuals R0=R1=R, writing M=min(2V,V+D), the unrecovered dimension is [2R-M]_+. Substituting R=[A-2BT]_+ gives exactly [2A-4BT-M]_+. No additional equality of special and generic coranks is used.

## 6. Independent audit of the generic multiple-owner local theorem

This is a local statement for one pair, and does not distribute one label across different pairs. Let V be the h by h matrix space, and quotient by k generic marked products plus P generic common products. Its dimension is U=[h^2-k-P]_+. Let J_l be the image of the matrix tangent at an owned marked product; let K be the span of (1,lambda_l) tensor J_l for z owned labels.

For z=1, the matrix tangent has dimension 2h-1 and contains its own marked product. The other generic products impose independent quotient conditions up to saturation. Thus dim K=min(U,2h-2).

For 2<=z<=h, move the selected generic factors to matching diagonal coordinates, and choose distinct slopes. The selected radial equations and owned mixed arms kill both scalar entries in the z by z selected square. Each cell in either adjacent strip has one scalar left; each cell in the (h-z) square has two. The remaining dimension is 2h(h-z).

There is an explicit ordered sequence of h(h-z) extra rank-one products, each imposing two independent common scalar equations on this remainder:

1. Use all coordinate products in the unmarked square; each removes its two entries.
2. For each unmarked index j, pair marked-row strip indices of distinct slopes and use (e_i+e_i') tensor e_j. Pair marked-column strip indices similarly. Each such product removes two remaining scalar variables.
3. If z is odd (necessarily z>=3), leave row index 1 and column index 2 unpaired. The product (e_1+e_j) tensor (e_2+e_j) removes the two leftovers: its selected-square and unmarked-square terms have already vanished, and the two remaining slopes differ.

This uses z products per unmarked j after the unmarked square, totaling (h-z)^2+z(h-z)=h(h-z). Every prefix has the asserted independent rank. Consequently the k+P-z extra products remove exactly two dimensions each until saturation at a suitable witness, hence generically. The universal upper bound from the sum of z tangents and ambient quotient then proves

    M=dim K=min(2U,2z(h-1)) for z>=2.

For z>=h, the first h selected marks already suffice, so the same formula holds. Both scalar projections of K have dimension

    J=min(U,z(2h-z-1)) for z<=h, and J=U for z>=h.

This follows by taking the sum of selected matrix tangents, whose dimension before quotient is h^2-(h-z)^2, and removing the z selected products and then generic extra products until saturation. Conditions witnessing M and J hold simultaneously because they are nonempty opens of the common mark/common-row parameter space.

Now add C0 and C1 independently generic scalar-only rank-one evaluation rows. On K-perp, the two scalar row families span spaces E0,E1 with

    dim E0=dim E1=U-M+J,
    dim(E0+E1)=2U-M.

Rank-one evaluations span each family. Sequentially selecting generic members achieves maximal rank both before and after quotient by a fixed subspace; this follows by choosing a vector outside the current span until saturation, then intersecting the corresponding nonempty minor opens. Therefore the added rank is

    min(2U-M, C0+C1, U-M+J+C0, U-M+J+C1).

Writing Rj=[U-Cj]_+, the remaining dimension is exactly

    max(0,R0+R1-M,R0-J,R1-J).

For R0=R1=R this simplifies to [2R-M]_+, since M<=2J. This confirms the stated local multiple-owner formula without presuming that rank-one rows parameterize a full Grassmannian.

The extension to actual block-diagonal global limits uses the verified transfer in Sections 2-4: generic marks are common actual mixed factors; each pair's scalar evaluation witnesses use its independent external differences at its own specialization; the final pair blocks remain separated. This still does not prove coupled core recovery with one label contributing to multiple pair blocks.

## 7. Audit conclusion and scope

Within the inspected proof chain, no concrete mathematical defect was found in the actual strip reduction, scalar-evaluation transfer, dynamic ownership, diagonal core bound, or generic multiple-owner local formula. The elementary steps above are independently reconstructed arguments, not reports copied from test success.

This conclusion does not certify the generic-corank divisibility theorem, all archived research, the exact finite-field implementation, a dense original Jacobian, an official Lean theorem, or the whole assigned parent. Those are separate audit obligations. Finite checks can validate implementations and produce finite witnesses, but cannot replace the nonzero-minor constructions for arbitrary parameters.

Most importantly, no currently audited argument justifies replacing the final pair-separated matrix by a coupled matrix and adding the separate generic ranks. Shared-label recovery across different pair blocks requires a genuine common specialization, or a proof of the appropriate joint nonzero minor on the correlated actual parameter space.

## 8. Follow-up: literal factor reconstruction and direct Jacobian review

Independently inspected the root agent's `audit/capture_factors.py` (SHA256 `3d12af579f23f04bdc3e195eb3af66838e411e7c42249abb1ce2a7665d34b9ad`) and `audit/literal_jacobian.cpp` (SHA256 `abe585bdf652381222df8046b5e5750d406b364783186334fbfbb6a442825916`). Compared both with the exact original `actual_block.block`, `verify.block`, `near_small.run`, and `check.verify` source.

The reconstruction is the same point system used by the successful compressed checks. `P[i,:,t]` and `Z[i,:,t]` are head columns, as follows directly from `Pi[i] @ P[j]` and `Zi[i] @ Z[j]` in the original solver. `U[i,t]`, `V[i,t]` are the actual tails. Pure first factors have coordinates `(1,tau[i,t])` in pair i. Mixed factors have pair components `amp[i,l]*(1,lam[i,l])`, and both long factors are the common diagonal mark at `W+l`.

The profiler copies accepted internal block returns, including their final retry state. The tested full-system trials all succeed at outer trial zero. If an earlier failed full-system trial were also captured, its duplicated block widths would violate the subsequent h/expected-rank checks for these formats; it would not silently certify a different system.

The independent C++ matrix uses row coordinate `(i*m+j)*m+k`. Its three column types are exactly `y[j]*z[k]`, `x[i]*z[k]`, and `x[i]*y[j]` in the appropriate tensor positions. It directly spans the literal tangent map; no compressed equations enter its elimination. The rightmost-pivot normalization and elimination preserve rank. All modular products are bounded by about one million for the supported primes, within the unsigned arithmetic used.

The root's inspected seven completed direct-Jacobian logs all report full rank: 648 by 702 for `(8,9,9),r=27` in both primes; 2700 by 2856 for `(12,15,15),r=68` in both primes; 3150 by 3300 for `(14,15,15),r=75` in both primes; and 7056 by 7308 for `(16,21,21),r=126` at p=1009. This is a finite direct check of the reduction's correspondence at those literal coefficients, not a proof by extrapolation of the general transfer.

## 9. Follow-up: exact source-matched replays of newer records

Retrieved the five executable sources from `generic-overmarked-core` and `multiple-owner-core`. Their Git blobs and SHA256 hashes match the original records exactly. Executed all five unmodified in the same Python environment with one BLAS thread; all exit codes were zero. Sources, stdout, command-result metadata, and SHA256 values are preserved under `replay_sources/` and `replay_logs/` next to this audit note; `replay_newer.py` records the replay procedure.

- Generic overmarked scan: all 15,230 widths, 9,362 direct and 67 rounded successes reproduced; stdout SHA256 `9f275fcf3b033272dd31766c51d2f07b9d057d6e25a617408d3e975612f7170a`, identical to original.
- Generic overmarked family: 10,000 arithmetic checks reproduced; stdout SHA256 `58f343a3d0f2b760c212a6bba20cff79e7e3b4c8417807ee099a2a5f374e7026`, identical to original.
- Generic overmarked verification: all 576 local cases and all six actual/limit checks completed in one invocation. Actual coranks were zero; limit coranks were 44,0,0 in each prime, with no strip retries. Full stdout SHA256 `683200ff763f595ea931dd8599cc73011ec6bc7cbecac957eeedc11940b7b1cd`. Splitting this stdout at the original interruption boundary yields exactly the original first-log SHA256 `ba4bf09b9823e01b28f54becd1a2952fe8c03f5c56c9f5aa37934af1da99ac23` and last-line SHA256 `34ee81f7c7d521b96ca7bed87125562702ca2c39f1d8a2b6b02c8c50a02e549f`.
- Multiple-owner scan: 2,606 formats, one-owner 1,389, multi-owner 1,553, additional 164 reproduced; stdout SHA256 `c842a66fab6a9d64cbb4c48633214ade9addf8dee67e959a6d1233861a491c10`, identical to original.
- Multiple-owner verification: 1,248 local cases per prime, same single GF1009 retry and zero GF1013 retries; stdout SHA256 `f5b0e7c2462e960e42668381925e7c72afd3ed2c7504cc4788e48c4bff3fa76a`, identical to original.

The newer checks do not add an independent full actual multiple-owner geometry test, and the generic overmarked actual check uses independent slopes rather than its formal one-parameter collision curve, exactly as the original record discloses.
