# Actual selected-label polynomial coefficient freedom; integer-left tangent rank by physical right blocks

30 December 2026 JST. Exact new local realization and a block-diagonal three-factor theorem. This removes the earlier global coefficient-space width bound c≥K(d+2) in the displayed integer-left block families. Mixed integer-rounding signs are not claimed solved. No finite rank scans.

## 1. Selected physical labels with arbitrary generic coordinate maps

Let C>0, d≥0, 0≤K≤C, W=C−K, r=(d+2)C−K. In the polynomial-matrix realization of
`AOP-2-ArbitraryFirstAxis-ActualPolynomialMatrix-IndependentRightPoleMaps.md`,
allow the column-specific leading coefficient matrix H of G(z) to be any invertible C×C matrix, rather than normalizing it to identity. The first K columns have degree d+1, the last W columns degree d+2. All arguments of that source remain unchanged after replacing the top coordinate basis by H: adjugate division gives the exact physical interpolation kernel, independence of leading coefficients gives the degrees, and simple determinant roots give nonzero primal B-column left null vectors and pointwise independent divided Gale columns.

We now prescribe m≤C SELECTED physical labels with arbitrary fixed pairwise distinct nodes t₁,...,t_m. In a coordinate basis of C^C impose
    row i of G(z) divisible by z−t_i,  i=1,...,m.
For the first K columns of this row prescribe arbitrary polynomial coefficients
    G_{i,α}(z)=(z−t_i)e_{i,α}(z),  deg e_{i,α}≤d.
The e_{i,α} are all independent free parameters: equivalently E_i: C^K→Poly_d arbitrary jointly for all selected i. The long columns of that row may have arbitrary quotient polynomial of degree≤d+1. For all unselected rows all coefficients with the usual column degree ceilings are free. This entire coefficient space is affine and irreducible. Invertibility of H and simplicity of all determinant roots is a nonempty open there: take diagonal scalar polynomials of the assigned column degrees, with the factor z−t_i in the ith selected diagonal entry and all remaining roots simple and mutually distinct and different from every prescribed t_i. At that diagonal example H invertible. Any prescribed finite further nodes can simultaneously be avoided by the unspecified roots, by the same example. Therefore the preimage of any NONEMPTY OPEN condition on the selected E-tuples meets this actual determinant/leading-coefficient open. We do not claim every EXACT special E-tuple satisfies it.

At t_i the row i vanishes, and simple determinant root implies rank C−1, so its actual left null row is a nonzero multiple of the coordinate row e_i^T. Choose exactly this coordinate row as b_i^T. The remaining physical labels are the remaining actual determinant roots; choose their nonzero left null rows. The degree≤d+1 interpolation kernel is exactly the span of the K short columns of THIS G; its actual divided coordinate maps at the prescribed physical labels are the arbitrary e_{i,α} above in that basis. The true primal B has row rank C: otherwise a nonzero constant vector in its common annihilator would be a kernel polynomial of degree zero, impossible since all generating columns have degree≥d+1>0 and independent leading coefficients. Thus this is a genuine physical parameter realization.

In particular any rank-open condition involving arbitrary E at ≤C selected physical labels, unrestricted outside evaluation nodes, and only the short module, holds for a nonempty open of the ACTUAL physical node/B space if it is nonempty in this free E space. Indeed the matrix construction provides one actual tuple with that condition; the dimension K of the module and rank of B are generic and actual on an open, and rank conditions on it are open in rational basis charts. The other named physical nodes may be assigned the remaining distinct determinant roots in any order. There is no assertion that one can prescribe all r coordinate maps at once, or that the free selected E's are independent from every pole map. Different local rank-open proofs may use different actual example tuples; intersection is then in the original irreducible (ordered distinct nodes, nonzero physical columns) parameter space.

## 2. The integer left-degree block theorem

Let a≥3, n integer with 1≤n≤a−2, b≥n, r=bn, d=a−n−2. Choose positive integers C₁,...,C_n with sum c. Put
    K_p=(d+2)C_p−b,   D_p=K_p−(d+1).
Assume 
    0≤K_p≤C_p for every p,
and ONE of the following two same-sign gates:
    (U) K_p≤a−2 for all p;
    (L) K_p≥a−2 for all p.
Then the actual generic tangent rank in C^a⊗C^b⊗C^c at r pure marks is min(abc,r(a+b+c−2)).
In particular no requirement c≥K(d+2), K=Σ_pK_p, is made. The theorem is not a claim for mixed signs in these blocks.

Use the exact rational-normal-curve conormal module and ordered-pair derivative from
`AOP-2-Arbitrary-FirstAxis-IntegerLeftDegree-Actual-OrderedPair-Diagonal-Derivative.md`
and the prior physical integer-left source
`AOP-2-Arbitrary-FirstAxis-IntegerLeftDegree-CoefficientSpace-Actual-FullTransfer.md`.
Number the bn actual marks as (i,p), i∈{1,...,b}, p∈{1,...,n}. Choose the physical right factor C^c=⊕_p C^{C_p}, with the primal factor for label (i,p) wholly in block p. This is an actual constrained irreducible product of node/vector spaces. For each p, there are b polynomial interpolation rows in its block; by §1 with C=C_p,K=K_p the degree≤d+1 kernel U_p has exactly dimension K_p, with generic physical B_p full row rank (indeed b=(d+2)C_p−K_p≥C_p). The direct sum U=⊕U_p is the true degree≤d+1 interpolation kernel of the whole physical B, not a new abstract module: each evaluation row touches exactly its block. The actual divided map E_{i,p}:U→Poly_d is identically zero on other blocks and is the true coordinate map on U_p.

Choose the left Gale grouping I_i of size n and its actual free-row perturbation x as in the prior ordered-pair theorem. Left reduced polynomial module basis U_i(z) persists; the conormal variable for each group is an arbitrary vector of U. Baseline diagonal at label (i,p) is the polynomial U_i(p,z)E_{i,p}(G_i), where U_i(p,z) is a fixed nonzero degree n−1 polynomial. Generically E_{i,p}|U_p has rank min(K_p,d+1): use §1 with a single selected label, then intersect all actual rank opens. If K_p≤d+1, its baseline kernel is zero. If K_p>d+1, E_{i,p} is onto Poly_d, and its kernel K_{i,p} has dimension D_p>0. All baseline kernels/cokernels and first-order operators are physical, with fixed separate block p. For positive D_p, the missing diagonal rows at each label are precisely the n−1 evaluations at the other labels of I_i, exactly as in the prior derivative proof. For zero baseline kernel block we need no transfer to establish injectivity.

## 3. Actual row-routing and selected-label rank witness

For each p with D_p>0, retain the first m_p=min(D_p,n−1) of the n−1 ordered-pair rows at each target group, labeled by steps s=1,...,m_p (other physical positions l≠p). Assign the row at group i, step s, to the single source j=i+s modulo b. Since b≥n, all assigned sources are distinct and nonself. For fixed p the actual free-row perturbations x for this choice are exactly the same legal row-routing choices from the earlier integer-left proof: each pair's n−1 differences x_{j,l}−x_{j,p} may be prescribed freely, fixing the free row coefficient to 0. The nonzero geometric factors P_j(t_{i,l})/(t_{i,l}−t_{i,p}) may be included in the normalization. A source j receives exactly m_p rows from m_p distinct target groups; hence after routing its block rank is the rank of these actual scalar functionals
    E_{i,p}(G)(t_{i,l}),   G∈K_{j,p}=ker E_{j,p},
with i distinct and i≠j.

We prove the full rank of these m_p rows on a nonempty open of the actual p-block geometry. Only m_p+1 physical labels in that right block are involved: the source label (j,p) and the m_p target labels (i,p). Since K_p≥d+1+D_p, K_p≤C_p, we have m_p+1≤D_p+1≤C_p. The selected-label lemma therefore applies. Fix their distinct physical nodes. Choose E_{j,p} onto Poly_d and prescribe the m_p independent target maps so that their evaluated rows at the other physical nodes t_{i,l} restrict to independent forms on the kernel dim D_p; evaluation on Poly_d is always a nonzero linear functional. These other nodes are labels in other right blocks l≠p. For this SINGLE local witness they can be fixed arbitrarily all distinct and different from the selected p nodes; if several of them lie in one other block, no polynomial map restriction is being imposed there, only their node values. Existence of a generic physical interpolation module at arbitrary fixed distinct nodes in that block follows also directly from grouped coordinate primal marks: distribute its b labels between C_l coordinates in counts d+1 or d+2, which gives exact dimension K_l and true B_l rank. Thus we can complete the rest of the geometry at distinct nodes (or use freely varying remaining nodes), and §1 constructs the actual p-block maps with the desired rank condition. Remaining generated p roots avoid the fixed other-node set by §1. The condition is nonempty open in the actual irreducible constrained geometry.

Intersect these finitely many nonempty local rank opens for all sources j in the actual common right geometry. This is legitimate even though their witnesses used different selected labels and their full E-tuples cannot all be arbitrary together. After routing, the p-block has rank b m_p. For each p separately this gives one nonempty open rank condition in the common actual x/right geometry, where x now allowed to vary freely; although the routings for different p need not agree, the opens intersect. The p-block separation holds for EVERY x because each physical label uses only its p right module. This is exactly why grouped actual right factors are used, rather than abstract independent generic row choices.

## 4. Actual total rank and scope

Under gate (U), if K_p≤d+1 the baseline already injects that entire p-part; if K_p>d+1 then D_p≤n−1 because a−2=d+n, and the routed derivative kills its whole baseline kernel. Thus the first-order Schur (on actual common physical parameter chart) makes the diagonal injective on the entire bK-dimensional true conormal variable domain. The conormal is zero, i.e. full tangent span. The sign is correct since K=ΣK_p≤n(a−2), and
    abc−r(a+b+c−2)=b[K−n(a−2)]≤0.

Under gate (L), every K_p≥a−2≥d+1, so the baseline diagonal at every label has full d+1 rank, and D_p≥n−1. When n>1 each p derivative fills all b(n−1) missing rows. If n=1 no missing rows exist and the baseline suffices. Hence the true diagonal map reaches full row rank r(a−2) on the actual bK domain and the true conormal dimension is bK−r(a−2)≥0, exactly expected. Leading nonzero minors under actual left perturb yield genuine characteristic-zero physical marks; generic rank follows. No arbitrary mixed-sign combination used.

## 5. Explicit arithmetic weakening and true perfect ranks

Write A=a−n=d+2. A convenient sufficient choice is C_p differing by at most one, namely floor(c/n),ceil(c/n). The actual block gate then requires
    0≤A floor(c/n)−b,
    (A−1) ceil(c/n)≤b,
plus either A ceil(c/n)−b≤a−2 or A floor(c/n)−b≥a−2.
(If c/n integer, both use that value.)

At a true integer-left perfect shape r=bn, c=n(b+a−2)/A, suppose A divides b+a−2, so c is a multiple of n. Set all C_p=(b+a−2)/A, so K_p=a−2. Then the rank theorem applies at once for
    b≥max(n,(A−1)(a−2)),
since that is exactly K_p≤C_p together with b≥n. This is a strict quantitative improvement over the old coefficient-independence gate c≥n(a−2)A, which on these rays requires b≥(a−2)(A²−1). The new condition requires O(a²), rather than possibly O(a³), for general a. The congruence and exact threshold stated here matter; no inference to every nearby critical format. Likewise the explicit nonperfect same-sign block gates can be used directly, including block sizes unequal by 1. Mixed-sign block rounding and true noninteger left degree remain unproved by this note.