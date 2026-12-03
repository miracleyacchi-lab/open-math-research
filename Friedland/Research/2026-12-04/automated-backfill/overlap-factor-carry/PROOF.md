# Overlap-factor carry: general pair-bin quotient and multi-bin transfer
Date 2026-12-04 JST. Target `Arxiv.0805.3777.isGenericRank_of_le_critical`, also a partial result for its public reduction R3.H3. This is a mathematical proof of a new sufficient condition, not a complete solution, not a Lean-checked submission. No literature priority claimed. GitHub communication explicitly paused. The proof below is independent of the earlier cross-slot and RS normal-sum theorem; the earlier work is used for comparison and motivation only.

## 1. Statements
Work over C. Let 5<=a<=b, h=a+b-2, R=(a-1)(b-1), r=R+1-δ, K=ab-r=h+δ, v=h-δ. Assume 2<=v<δ (thus 2<=δ<=h-2). For c<r put k=r-c>0, e=r-2k>0. Write δ=n v+w with n>=1, 0<=w<v.

For m>=1 and L>=1 define admissibility A(a,b,v,m,L) by

    2L+m <= a, and either
    (I) L <= min(v,b-m-v), or
    (II) b-2L-m >= v-1.

If w=0, use m=1. If w>0, choose m distinct pairs (η_i,l_i) from {0,1}×{0,...,n} such that the intervals

    [η_i(b-2)+l_i v, η_i(b-2)+l_i v+w-1]

are disjoint. For m=1 this is automatic. Let B_m=ceil(mw/v), L_m=mn+B_m. Let e=qm+s, 0<=s<m. The theorem is:

    m<=e, A(a,b,v,m,L_m), and
    e n + q B_m + ceil(s w/v) <= k

imply that the sum of tangent spaces at r generic rank-one tensors of format (a,b,c) equals the full ambient space. Therefore the generic rank is <=r. If r=ceil(abc/(h+c)), equality holds. This applies to arbitrary sizes with these explicit hypotheses, not merely a finite box. A useful simpler sufficient condition uses m=1, L=ceil(δ/v), eL<=k and A(a,b,v,1,L).

The local results proving this theorem are stronger: with L pairs and one carry, under A and 2L+1<=r, the map from the carry normal to the direct sum of L pair quotients has rank min(δ,Lv). With m>=2 carries, n private pairs per carry and B>=1 shared pairs, L=mn+B, under A, 2L+m<=r and the disjoint-offset condition, the added rank modulo all pure pairs is exactly

    mn v + min(B v,m w).

Here 'pairs' refer to pairs of distinct marked rank-one labels, and all labels of a cluster are distinct. The construction is on actual common pairs and actual Gale vectors, not independent Grassmannian normals. In particular, every one of the v=h-δ quotient directions is usable, not just the two cross-product slots available in the previous proof.

## 2. Actual normal spaces and the Gale dimension identity
Let x_i in A=C^a, y_i in B=C^b be generic ordered pairs. W=span(x_i⊗y_i) has dimension r by coordinate witnesses. Let Q=(A⊗B)/W. Write D_i=(A⊗y_i+x_i⊗B+W)/W, N_i=D_i^ann⊂Q*. A form in N_i factors through the quotients by x_i,y_i, of total matrix dimension R, and satisfies r-1 remaining rank-one evaluations. These have maximal rank generically: rank-one products span the whole quotient, so independent evaluations can be chosen successively. Thus dim N_i=δ and dim D_i=h. Similarly N_i∩N_j has dimension max(0,(a-2)(b-2)-(r-2))=max(0,δ-h+2)=0, by quotienting out both marked directions on each axis. All such conditions hold simultaneously on a nonempty Zariski open subset by irreducibility.

Take G of rank k, size r×k, row g_i, and let Z:C^r→C^c be surjective with kernel im G and columns z_i. The third-arm derivatives span W⊗C^c. Modulo that space, the tangent image is the image of ⊕D_i→Q⊗C^c, (d_i)↦Σ d_i⊗z_i. Its kernel identifies under 1⊗G with the annihilator of E=Σ N_i⊗g_i in Q*⊗C^k. Thus rank-nullity gives

    dim T_r = rc+rh-kK+dim E = abc-rδ+dim E.              (1)

It suffices to exhibit dim E=rδ. All evaluations and weights used below come from this construction.

## 3. A polynomial chart for finitely many marked labels
For s0<=min(a,r), mark (e_i,f_i), i=1,...,s0. Choose nonzero U_i (a of them), V_j (b of them) so all λ_ij=U_i V_j are distinct. The remaining r-s0 pairs are ((U_i^t)_i,(V_j^t)_j) for t=0,...,r-s0-1. A form in W^ann vanishes on the s0 marked diagonals. On the remaining L0=ab-s0 product nodes its coordinates obey the r-s0 Vandermonde moments. The rank is r-s0. With c_λ=1/∏_{μ≠λ}(λ-μ), Lagrange interpolation gives Σ c_λ λ^j=0 for 0<=j<=L0-2 (compare leading coefficients of interpolating z^j). Consequently

    P(z) ↦ (c_λ P(λ))_λ,   deg P<K,

is an injection into W^ann of equal dimension K, hence an isomorphism. At a marked label i the normal constraints are vanishing at precisely the h other nodes in its row or column. Thus

    N_i = P_i(z) C[z]_{<δ},
    P_i(z)=∏_{j≠i, j<=b}(z-U_iV_j) ∏_{j≠i, j<=a}(z-U_jV_i).   (2)

The coefficient columns z^t P_i have polynomial dependence on U,V, even if the product nodes collide. We may therefore prove nonvanishing of a coefficient-matrix minor at a specialization with collisions, then choose a true distinct-node configuration: multiply the nonzero minor by the nonzero distinct-node discriminant, and use that a polynomial ring over C is a domain. This does NOT identify the singular interpolation map at the collision point with a geometric normal. It uses the polynomial coefficient minor at that point only, then the genuine chart at a nearby generic point. All ranks certified in a marked subset lift to generic common pairs by nonzero minors on kernel-basis charts; disjoint clusters may use different witnesses, since the intersection of finitely many nonempty opens in the same ordered-pair space is nonempty.

## 4. Full pair quotient as evaluations at v common roots
Consider L disjoint pairs of marked labels, and m carry labels, 2L+m<=min(a,r). Assign their U row values in L blocks of two, with U values (A_j,A_j T^D), T=2, and m additional carry rows. All unmarked rows are singleton blocks. Block bases are separated by arbitrarily large multiplicative ratios, so all product-root ranges belonging to different blocks are disjoint. We can arrange this with A_j=ε^s for distinct integer s, for ε>0 sufficiently small, and several blocks with s=0 at suitably separated fixed positive bases. Two variants follow.

### 4.1 Progression model (I)
Let B0=b-m, D=B0-v>0. Use V values T^0,...,T^(B0-1) once each and m identical V0=T^(-B0-5) for the carries. For pair j choose marked V values T^p_j,T^q_j, with

    0<=p_j<min(v,D),  max(v,D)<=q_j<B0,
    q_j-p_j != D.

All 2L selected exponents distinct. Take p_j=j (j=0,...,L-1), q_j=B0-L+j. If L=v, cyclically permute q_j by one step; then no difference equals D, because v>=2. Otherwise q_j-p_j=B0-L !=D. This verifies existence under (I). The rest of the progression values are assigned to unmarked columns arbitrarily.

For pair j, their two row-root ranges overlap precisely at the v roots

    F_j roots = A_j T^D, ..., A_j T^(B0-1).

The excluded diagonal roots lie outside the overlap, since p_j<D and q_j>=v. Both cross roots A_j T^q_j and A_j T^(D+p_j) lie inside the overlap and are distinct because q_j-p_j!=D. At each cross root one polynomial may have multiplicity 2, but the other has multiplicity 1; hence common multiplicity 1. The m copies of V0 in rows give no common root because their two values differ by T^D and both are outside the progression. At other paired row blocks, the column-root sets of the two polynomials can meet only if q_j-p_j is 0 or ±D; neither holds. At singleton blocks they are distinct. Across different blocks the product ranges are disjoint. Thus the gcd is exactly the squarefree polynomial F_j of degree v. A carry polynomial P_s has only column roots at the paired block j, namely A_j V0 and A_j T^D V0, both outside F_j. Its other roots are in other blocks, so it is coprime to every F_j.

### 4.2 Outside-progression model (II)
Let B0=b-2L-m>=v-1 and D=B0-(v-2)>=1. Use the B0 progression columns T^0,...,T^(B0-1) for unmarked columns only. All first endpoints of pairs use the same Vlo=T^(-M), all second endpoints use Vhi=T^(-3M), all carries use V0=T^(-5M), with M> B0+D. The shifts by T^D of these three values and the values themselves are mutually distinct, and outside the progression and its shifted interval. At the pair's own block the row overlap gives v-2 distinct roots (none if v=2), plus the two cross roots A_j Vhi, A_j T^D Vlo. Although repeated columns produce multiplicities, each cross root is present in the other polynomial only as one column-root factor, so the common multiplicity is exactly one. All other roots at this block are distinct across the two polynomials except those stated. At other pair blocks column roots can coincide only if Vhi/Vlo is 1 or T^±D; it is neither. Singleton blocks do not coincide. Again the gcd F_j has exactly v distinct roots, disjoint across blocks; every carry P_s is coprime to all F_j. This model avoids L<=v by paying 2L extra progression columns. It allows e.g. L=5,v=4,a=11,b=14,m=1.

In either model P_u=F_j A, P_v=F_j B, with coprime degree-δ A,B, because deg P=h=δ+v. If A U+B V=0 for polynomials of degrees <δ, coprimality implies B divides U, hence U=V=0. Therefore the pair sum of normals is

    P_u C[z]_{<δ}+P_v C[z]_{<δ}=F_j C[z]_{<2δ},

by dimensions. Since K=2δ+v, its quotient is exactly evaluation at the v distinct roots of F_j. For a single carry P_s H with deg H<δ, these evaluations over L disjoint root sets have rank min(δ,Lv), by ordinary Vandermonde and nonzero scaling P_s at the roots. This proves the first local statement via section 3. Notice the extra v-2 quotient slots are genuine, not extra cross products postulated to exist in the generic geometry.

## 5. Several carries sharing several bins (arbitrary integer offsets)
Take m>=2, δ=nv+w, 0<w<v, n private bins for each carry, B shared bins, L=mn+B. Assign its Gale row 1 at its own n private bins and at all B shared bins, 0 elsewhere. Pure pair labels have the coordinate row of their bin. The pair quotients from section 4 reduce the additional-rank calculation to actual evaluations at all F_j roots. The private maps have rank nv per carry, so the remaining input is H_i=A_i(z) J_i(z), where A_i is the product of F_j in the private bins of carry i, and deg J_i<w.

Choose the shared block bases positive finite constants with large multiplicative separations. Of carry i's private blocks let l_i tend to zero and the remaining n-l_i tend to infinity. Choose carry row i itself to tend to zero if η_i=1, to infinity otherwise. All unused row blocks tend to infinity. Assign distinct nonzero integer exponents of ε to all nonshared blocks to guarantee separated product ranges for small positive ε. The V's are fixed positive values from either model. Let L_low be the total number of low private blocks, C_low the number of low carry rows. Normalize each polynomial factor with an infinite root by dividing by minus its root; those with zero root limit tend to z. These nonzero scalar normalizations do not change ranks. At any of the fixed shared nodes,

    P_i(z) → z^(2L_low+C_low+(b-2)η_i) C(z),
    A_i(z) → z^(v l_i),

where C(z) is the common product of the two column roots U_u V0,U_v V0 in each shared bin. Explanation of exponent: the column roots from all low rows count 2L_low+C_low-η_i, because its own diagonal is excluded; its own row contributes b-1 low roots exactly when η_i=1. The carry V0 is common, so C is independent of i and is nonzero on every shared F_j root. Normalizations of A_i and P_i are by constants only. Hence the remaining columns evaluated at all Bv positive distinct shared nodes tend to a common invertible row scaling times monomials of distinct degrees

    (b-2)η_i+v l_i+j, 0<=j<w,

plus a common exponent. Their degrees are distinct by the offset assumption. A generalized Vandermonde with distinct positive nodes and distinct nonnegative integer powers has rank min(number of nodes, number of powers): a nonzero linear combination of s distinct monomials has at most s-1 distinct positive roots. This follows by induction on s after dividing by the least power and applying Rolle's theorem to the derivative, whose at most s-1 terms have distinct powers. If there are more columns than rows, take a square subset. Therefore the limiting matrix has rank min(Bv,mw), and some sufficiently small nonzero ε has that rank. Private ranks are exactly mnv for every such ε, by ordinary interpolation. The additional rank is mnv+min(Bv,mw). The upper bound follows from the input and output dimensions and rank-nullity on the private constraints. This proves the second local statement, via the genuine polynomial chart of section 3. In particular, any m<=n+1 is allowed by choosing η_i=0 and l_i distinct, and sometimes up to 2(n+1) using both row orientations. For any m, existence of disjoint offsets can be tested by greedily selecting equal-length intervals sorted by their starting points (an elementary interval scheduling argument). No finite-dimensional numerical assumption is used here.

## 6. Global assembly, exact upper bound, and plateau reduction
Use k pure pairs of labels, with two labels in each Gale bin. Their contribution is 2kδ by generic pair directness. There remain e=r-2k carries. Split them into q groups of m and one group of s<m (if nonempty). Each group of t carries receives tn private bins plus ceil(tw/v) shared bins, all disjoint from bins allocated to other groups. For t=1 apply the single-carry theorem with L=ceil(δ/v); for t>=2 apply section 5 and a subset of the m offsets. Admissibility A is inherited by smaller t since L_t is monotone in t, and both alternative inequalities are monotone. The global bin budget is en+q B_m+ceil(sw/v). By hypothesis it is at most k. The number of labels in each local cluster is at most r because the bins and carries are selected from actual labels. Nonempty opens for every cluster and unused pure bin have simultaneous witnesses in the same common ordered-pair parameter space. The pure G rows ensure rank k. Disjoint bin supports imply direct sum between clusters, so dim E=rδ. Equation (1) gives full tangent. Dominance of the polynomial rank-r sum parametrization follows from the full differential over C; its constructible image contains a nonempty Zariski-open set. Parameter counting at r-1 excludes lower rank if r is expected, proving the desired genuine generic-rank equality, not merely border rank.

For fixed (a,b,r), the maximal c within the critical range for which the dimension count permits rank r is N=min(R,floor(rh/(ab-r))). If full tangent holds at N, project C^N onto any smaller C^c: the projected tangent arms span their target because each arm projects to the corresponding arm (including possible zero factors, which do not spoil a rank witness); equivalently dominant rank-r parametrization projects dominantly. Hence all formats with expected rank r and c<=N follow. The public reduction R3.H3 of the original problem explicitly asks for this N when a>=4, r<R, b<=N, expected rank r, and no pencil sufficient condition on any axis. We verified that our hypotheses cover many such plateau instances (see audit.log); this is only a partial proof of R3.H3. Its full exact Lean statement was read at https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R3.H3 on 2026-12-04 JST; no GitHub access, no change to existing lease/PR, no formal solution claimed.

### Illustrative perfect families (not the scope of the theorem)
For every integer u>=2, (a,b,c;r)=(8,5u+4,20u+10;32u+16). Here δ=3(u+2), v=2(u+2), n=1,w=u+2, k=6(2u+1), e=4(2u+1). Use m=2,B_m=1,L_m=3 and offsets 0,v. Condition (I) holds and the budget is en+e/2=k. Also eδ=kv, equivalent to r(h+c)=abc, and the sorted critical range holds. Thus this is a perfect infinite family with exact rank.

For every integer H>=4, (a,b,c;r)=(13,8H-11,56H-88;91H-143). Here h=8H, δ=5H, v=3H, n=1,w=2H. Write t=7H-11; k=5t,e=3t. Use m=3,B_m=2,L_m=5. The three offsets 0,3H,11H-13 are obtained from (η,l)=(0,0),(0,1),(1,1), and the length-2H intervals are disjoint since 11H-13>=5H. Condition (I) holds since 5<=3H and 5<=5H-14; the mark bound is exactly 13. The global budget is 3t+2t=5t=k and eδ=kv, giving a perfect equality again. These are examples, not the general proof's limitation. No novelty relative to literature is asserted.

## 7. Verification, failures and limits
- `verify.py` tests both root-overlap models, exact multiset gcd checks, actual quotient evaluation ranks and smaller full polynomial coefficient matrices over GF(1000003), GF(1000033). The preceding version (`verify_v1.py`) checked 118 cases with one shared bin; expanded final suite checks 50 stratified instances including multiple shared bins and outside-progression model, no retries. Full coefficient matrices in the expanded suite are checked only when (2L+m)δ<=250; larger tests check the exact quotient map. An unsafe matching q-p=D is explicitly rejected (extra common roots). A larger sample was attempted twice but exceeded the tool's execution limit, so not counted as completed.
- `global_check.py` checks 14 actual RS models via independent reconstruction of W^ann and each marked normal, including the Lagrange map and weighted rank. It checks 16 actual global common-pair/Gale witnesses (8 formats, two primes each); for 5×6×9 and 5×7×11 it also checks the full original Jacobian directly, while the other six use exact cluster ranks and the proven identity (1), not a dense original Jacobian. Inputs deterministically regenerated from the recorded seeds in the scripts. All arithmetic is integer modular. An earlier attempt of the independent reconstruction had int64 overflow in W@L because W was returned unreduced; fixed by reducing W modulo p immediately, then reran all tests. `first_attempt.log` preserves the failure, not a mathematical counterexample. `global_v1.py` is the earlier one-shared-bin check (imports its matching earlier implementation).
- Bounded comparison (5<=a<=30,a<=b<=60,b<=c<=R): 39,793 formats pass the new sufficient condition while failing the preceding pure-group condition and cross-only condition. 572 are perfect. This is a comparison of explicit sufficient conditions, not new solutions relative to all literature or all prior work. 3,407 corresponding maximal-rank plateaux pass, 3,406 also satisfy the public H3 no-pencil condition. No finite bound on unsolved dimensions is established. Counts in audit.log, which classifies by priority among constructions, not double-counting.
- Local Lean unavailable (see environment.log). The candidate module contains elementary coprime relation and budget/exponent lemmas, not the normal-space geometry, interpolation theorem or original target. No official checker, axiom audit or compilation success. Exact target statement copied by reference from public problem page, not verified against a locally built pinned dependency. No GitHub operations; all new files unreflected. No official submission.
- Main remaining obligations: remove 2L+m<=a (marked pairs no longer simultaneously coordinate), relax both progression-count inequalities, remove bounded offset availability, and achieve optimal global packing when eδ<=kv but the current cluster budget fails. Other δ regimes (especially δ>h-2) still require different methods; pair-normal intersection makes current pure-bin method impossible there. This work does not prove full Friedland.

References: S. Friedland, On the generic and typical ranks of 3-tensors, https://arxiv.org/abs/0805.3777 ; public formal target https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical ; R3.H3 https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R3.H3. Prior local archive FRIEDLAND_CROSS_CARRY_20261204.zip and RS archive used for comparison. No assertion of research priority.
