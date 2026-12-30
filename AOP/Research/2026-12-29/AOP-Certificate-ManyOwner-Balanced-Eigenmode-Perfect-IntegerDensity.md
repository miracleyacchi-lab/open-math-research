# Genuine many-owner perfect mixed rank at integer row density by balanced eigenmode ownership

This is an actual mixed theorem with a number K of true owner points proportional to A width n. It is not obtained by treating owner directions as free arbitrary vectors: their exact graph tangent forms in each A eigenmode are used. It also has a direct pure perfect ray consequence.

## 1. Literal hypotheses

Let W be a physical even core with M even, w projective dimension sum and C=w−1. Choose integer q with w≤q≤M/2, using the genuine additive half support of AOP-Certificate-General-H-FullHalfSupport-InterpolatingDigitWeights.md of size q in each parallel half. Use the earlier cyclic rotated order (the endpoint condition is harmless here). Choose n≥1, integer 1≤t≤q, K=t n. Use inclusive radial counts
   P=(M−q)n, Q=q m−t C
in A width n, B width m. These satisfy exact
   Pm+Qn+K C=Mnm.
The actual external A-fiber count is α=Q−K=q m−d, d=t(n+C). Assume m≥d+K (or any sufficient larger m). Then the genuine mixed span with K true full points, P−K external B fibers and Q−K external A fibers is full. The stated inequalities ensure P≥K (since M−q≥q≥t) and α≥0.

## 2. Graph and exactly balanced owners

Kill all outside physical coordinate words tensored with A. On selected half words E_z,e_z, z modulo q, let T cyclic shift, Fourier eigenvectors v(τ), τ^q=1, projected actual full pure moment words. On A choose D the q-th root of forward n-cycle K_A, with v_λ eigenbasis and distinct δ_λ, D^q=K_A. (Any D with the analogous distinct-mode properties works.) Take all qn genuine pure graph radial marks
   [e(v_full(τ))−τδ_λ E(v_full(τ))]⊗v_λ .
No extra chain links. The independent outside and graph marks total (M−2q)n+qn=P, with quotient E_z A and e_z a↦E_(z+1)D a.

Choose any t distinct τ values and designate their graph marks as true owners in EACH of the n A eigenmodes λ (same τ choices or any fixed selection). Exactly K=t n owners; all other old marks are external B fibers. Their actual B labels b_i are free parameters, to be chosen linearly independent (possible m≥K).

The genuine projected owner residual tangent has the following exact decomposition. At owner (τ,δ) in A mode δ, its A-arm along any other D eigenvector v_λ gives nonzero common scalar times v(τ)⊗v_λ, since graph projection of its W label at λ is τ(δ_λ−δ) v(τ). These are n−1 actual independent A directions, and zero along its own eigenline (already radial). Its true W-arm at its own A eigenvector has the w-dimensional normalized half coefficient space V_W^(τ). This is exactly the full tangent digit rank proved in the genuine additive support source: after normalizing nonzero Fourier coefficients, the upper variations X+shift(X) and lower variations (shift−I)Y have their stated dimensions and zero intersection by the additive boundary sum argument. This rank proof uses only the half-word support and T; it is unchanged with no links, since each E_z times the own A eigenvector is a distinct quotient coordinate. Thus the W directions are truly w-dimensional in that eigenmode, independent of the other A modes, giving n+C residual dimension. Restore the Fourier coefficient normalization as needed; in what follows V_W^(τ) denotes the unnormalized actual q-row coefficient space of dimension w.

## 3. Actual external edge packet and exact per-mode annihilator

At every full slot z≥1 use m genuine external A labels E_z+μ e_z with B vectors the eigenbasis of a transport T_z on B. At z0 use m−d such labels with vectors an eigenbasis of T_0 on L_0, an (m−d)-dimensional subspace of B. Count q m−d=α. Initially use arbitrary invertible operators on their fixed spaces as a rank-minor specialization, with columns v in source slot, T_z v in the e-part target. At diagonalizable specialization these become the literal true pure W labels E_z+μe_z by invertible column operations. All graph owners and external B radial directions remain genuine.

Take fixed K_dual⊂B^* of dimension d, L_0=ann(K_dual). Choose extension M_0 on B preserving L_0, with restriction T_0. Set R_z=T_z^*...T_(q−1)^* for z≥1 (R_q=I). Choose a scalar s nonzero and distinct from every eigenvalue λ of K_A. Set
   R_1=(-1)^q (M_0^*)^{-1}s^{-1}I.
All other suffix matrices R_z (2≤z≤q−1) are free invertible maps, determining full T_z by ratios. For annihilator f_z:A→B^*, full edges give f_z=(-1)^(q−z)R_z f_0∘D^(q−z), and deficient z0 gives f_0(a)−s^{-1}f_0(K_A a)∈K_dual. Hence on each A eigenmode exactly
   F_λ=f_0(v_λ) ∈ K_dual
(no other packet restriction on F_λ). This is because the nonzero scalar 1−λ/s is invertible and there is NO deleted radial coordinate in this graph.

For an owner i at δ_i≠δ_λ, its actual A-arm gives exactly ONE homogeneous scalar condition on F_λ: evaluation of its nonzero moment coefficient vector over q slots at b_i, times the invertible nonzero scalar δ_λ−δ_i. For an owner i at δ_i=δ_λ, its actual W tangent gives w scalar linear conditions, with the true q-row coefficient space V_W^(τ_i) of rank w. The per-slot evaluations are F_λ(R_z^vee b_i) times known nonzero Fourier/spectral factors (with z0 simply F_λ(b_i)). There are exactly K−t nonmatching owners and t matching owners in this mode, so total conditions
   (K−t)+t w=K+t C=d.
We prove their full rank on K_dual.

## 4. Explicit feasibility of all actual per-mode forms

Fix a single λ temporarily. Decompose the d-dimensional primal-dual coordinate space for linear functionals on K_dual as a direct sum of K−t blocks of dimension1 (one per nonmatching owner) and t blocks of dimension w (one per matching owner). For each owner choose its q slot-evaluation rows supported in its own block so:
- nonmatching owner: its one actual nonzero moment linear combination is nonzero;
- matching owner: multiplying its actual rank-w W coefficient matrix by the chosen q-by-w evaluation rows gives an invertible w-by-w matrix.
Such choices exist directly by rank of the moment form or W matrix. In the matching case also require the rows at slots0,1 to be nonzero independent; in nonmatching require both nonzero. These are nonempty Zariski opens in each freely chosen row matrix (q≥w≥2, so row independence is possible). Their finite intersection with the required rank open is nonempty. Known nonzero Fourier/spectral factors can be absorbed into the chosen rows.

These choices are not yet assumed physically independent. To realize them, let u_i,u'_i be the intended restrictions of b_i and M_0^{-1}b_i to K_dual, absorbing the nonzero common sign/scalar in R_1 so u'_i encodes the desired slot1 row. On each owner block choose an invertible linear map taking u'_i to u_i. This exists for both nonzero scalars in dimension1, and for the two nonzero independent rows in dimension w. Combining blocks gives a single invertible quotient map on B/L_0. Lift it to an invertible M_0 on B preserving L_0. Choose b_i with the prescribed restriction u_i and independent full B vectors by adding distinct independent L_0 components (dim L_0=m−d≥K). Then the restrictions of M_0^{-1}b_i are exactly u'_i by that quotient map. Thus the slot0 and1 rows are simultaneously genuine with one common M_0, and R_1 determined as above.

For each slot z≥2, choose independent full B target vectors with the prescribed restrictions of its evaluation rows, again adding independent L_0 components; choose invertible R_z^vee taking the independent b_i family to those targets. They are freely selectable suffix maps, so all actual full transports exist by their ratios. This realizes EXACTLY the desired full rank d constraints on the fixed mode K_dual.

Now make all modes simultaneous. The parameter space of M_0 preserving fixed L_0 invertibly, all freely chosen invertible suffix matrices z≥2, and independent actual owner B labels is irreducible (open products of affine block matrices / general linear groups and vector spaces). The perfect determinant condition on a particular mode λ is a nonempty Zariski open there by the just-proved physical feasibility; its formulas are polynomial or regular rational with invertible denominators. Intersect these finitely many opens for ALL n modes. This is nonempty. In that same actual parameter tuple, every F_λ is killed, so the projected full owner/packet span is full. No premise that projected owner vectors are independently arbitrary was used: the per-mode forms were explicitly realized with the common slot0/1 transform and actual shared suffix matrices, and only then the irreducibility intersection.

Finally full rank is a nonempty minor-open in the actual-column transport matrix variables T_z and fixed L_0 (and chosen owner labels). Perturb to the dense simple-eigenvalue invertible loci for T_z on their spaces, keeping rank; changing each fiber's B basis to its eigenbasis realizes exactly the genuine physical labels E_z+μe_z. All old owner and radial labels remain actual. The resulting mixed span is full, as claimed.

## 5. Pure perfect ray consumption

When t divides M−q, take J=(M−q)/t B blocks of width m and I A blocks of width n, K=t n genuine own points in every cell. Then inclusive row count KJ=P and col count KI=Q if q m=t(n I+C). For any I in a sufficiently large compatible progression (e.g. choose n coprime q if needed), m is integer and satisfies the local large gate. Each local true K-owner mixed rank is exactly the theorem above. Local parameter projections from the full point-label product are surjective (the K shared owners in that cell are precisely its own points, other row/column marks disjoint), so all local full opens intersect globally. The coordinate-block tangent decomposition gives actual pure full rank at
   a=n I, b=J m=(M−q)(a+C)/q, r=K I J=(M−q)a.
This is exact perfect count, hence all expected ranks by deleting/appending. This consequence is a perfect integer-density affine ray, not an arbitrary nonperfect adjacent rank or interval. No Lean or novelty-priority claim.
