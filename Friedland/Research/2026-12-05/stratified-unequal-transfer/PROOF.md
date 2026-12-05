# Rank-stratified quadratic recovery and unequal-group transfer

2026-12-05 JST. Target `Arxiv.0805.3777.isGenericRank_of_le_critical`. M: mathematical sufficient theorem, exact local rank and transfer reduction, unbalanced nonperfect infinite families. C: exact executed finite-field certificates, including seven unbalanced perfect formats. P: no new Lean formalization. O: original conjecture open. Starting ledger blob `420261cbfad6744510e7fd6209af856241c8b7a5`. Source `de4c0efe6f5b15b0994c9d4acdd21c450c700c8e`. Dependencies: rotating-cells `664244aea4a5b00011d2e11ff915820ea9e0a265`, exact-cross-rank `f4ba61852816aa12134ee2d2ab87d0b7b4514027`, rotating-quadratic-recovery `aa0652412c489fd5dc31d78db602c3058e2a0f7e`, low-rank-exclusion-quadratic `2508db6fe1f967e1ace9806cce6501bfaa2065c4`. Latest ledger and preceding proof read. The results here depend on these prior mathematical constructions; no complete independent re-audit of every historical proof, or literature-priority claim.

## 1. Model and hypotheses

Write a=2n, b=2d, c=a+2d-2+s, D=ds, q=Q, e=D-q, k=q-1, T=b+c-2, and r=ad+q. Throughout the rank-stratified theorem assume a>=b, d>=2, s>=1, d<=q<D<=c-b, d(c-1-a)>=c-1, and 2e+k<=T-1. A local group has m distinct row-pair indices (1<=m<=n). In the global one-hot application additionally 2<=q<a and M=ceil(a/q). There is no requirement a=mq or perfectness in the local theorem.

Use the previous actual rotating baseline: two marks per 2D row-block/2D column-block cell, all third labels on a common moment curve. Its generic normal is the displayed model sum of alpha tensor beta tensor root spaces L_(p,j), each of dimension s, with a+b-2 common cross roots. At the shared-alpha frame specialization its model row p has F_p=sum_j beta_(p,j) tensor f_(p,j), f_(p,j) in L_(p,j). The true baseline kernel can be larger at that special frame; we only prove injection on the model and then intersect the nonzero-minor open with the prior generic exact-baseline-kernel open. This distinction is essential. The preceding geometric proof gives exact actual generic normal dimension aD, and the complete-cross GM-MDS identity gives U_p=sum_j L_(p,j) direct, dim U_p=D and dim sum_(p in I) U_p=min(|I|D,c) for distinct pair indices. Normalize beta_(p,j)(y)=1 for common all-ones y when using the coalescent witness. Incomplete sets of cells have the conservative prior GM-MDS rank lower bound

    rank >= min(c-4, sum_j min(s n_j,c-a)),                        (1)

where n_j counts surviving cells in column j. To recall why, select up to s polynomials per cell by adjoining distinct private auxiliary roots to each degree-(c-s) root product to get degree c-1. Cap each column by c-a, each row by c-2d (automatic since D<=c-b), and the total by c-4. A sublist within one cell shares c-s roots; within a single row or column it shares respectively 2d or a roots; if both indices vary it contains a diagonal pair with at most four common roots. These are precisely sufficient intersection bounds in the GM-MDS set-system theorem. All selected polynomials are elements of the actual root spaces; auxiliary parameters are not extra tensor points. Nonzero minors hold simultaneously on the common polynomial node space. We use no unproved exact incomplete-cross formula.

## 2. Rank-stratified incidence lemma

Let W be a finite-dimensional space of tuples, with a linear map F -> G_F in B0* tensor S0*, where dim S0=k. Require that G_F=0 implies F=0. For every h>=1, suppose the cone of F in W with rank G_F=h has dimension at most

    h k - h(h-1)/2.                                               (2)

Then a generic v:S0->B0 makes the linear map from W to quadratic forms, F -> (u -> G_F(v(u),u)), injective. Indeed, for fixed rank-h G the space of v with this quadratic identically zero has codimension h k-h(h-1)/2, by putting G in rank normal form and counting symmetric entries involving at least one of the h active coordinates. In projective tuple space, the rank-h stratum has dimension at most the right side minus one. Its incidence with the bad v has dimension strictly below dim Hom(S0,B0); the finite union of the closures of these images is proper. This generalizes the previous minimum-rank incidence lemma, and is a statement over C. In particular rank-1 and rank-2 tuples need not be excluded if their strata have sufficiently small dimension.

## 3. Arithmetic rank-strata certificate on the actual pure-right model

Let S be a generic q-dimensional third-factor subspace, K=ann(S). Define the pure-right relation space R by g_p=sum_j f_(p,j) in U_p intersect K and sum_p g_p=0. The complete-cross identity and the prior generic common quotient/Dilworth truncation give

    dim R = [m e+q-c]_+ = R0.                                      (3)

For clarity, the generic quotient formula for subspaces of dimension >=q says their sum after intersection with K has dimension min over partitions of the sum of (dimension of each original block sum minus q). Omit spaces of dimension <=q, whose intersections are zero. This formula follows from intersecting-submodular integer allocation and the Hall-Rado independent representative theorem, as proved in the pinned exact-cross-rank record. Here the individual complete spaces have dimension D and all block sums have dimension min(jD,c), so the quotient sum has rank min(me,c-q).

Choose integers t,g with 1<=t<=m, 1<=g<=min(d,k,b-1). Require

    g t s <= min(q,c-4),  t s <= c-a,
    d [s m-(c-a)]_+ <= (m-1) q.                                   (4)

Select t distinct rows in every column cyclically, row indices (tj+l) mod m, l=0,...,t-1. Each row is selected at most C0=ceil(td/m) times. Set beta=(1,0) on selected cells and (0,1) elsewhere. This is a legitimate choice of the line parameters of the shared-alpha model: a group uses distinct pair indices, so its partner rows outside the group can choose independent beta lines.

Any g distinct selected-column sums of polynomials lie in a direct sum of gts-dimensional selected cell spaces by (1),(4) and D<=c-b. Their restrictions to generic S are independent because gts<=q. This holds simultaneously for every such set of columns. Hence rank G|_(B x S)<=h<g (G=sum_p F_p) implies at most h selected-column outputs are nonzero, and every selected cell outside those at most h columns is zero. Pad the exception set to exactly h. Delete the t(d-h) selected cells outside it.

Let r_p be the number deleted from row p and e'_p=[e-s r_p]_+. Because r_p<=C0,

    sum_p (e-e'_p) = sum_p min(e,s r_p)
       >= ceil(t(d-h) min(e,s C0)/C0) = L_h.                       (5)

This is valid even when the surviving dimension of a row falls below q; such a row contributes zero after the common cut. It removes the previous requirement D-s ceil(td/m)>=q.

For a subset I of j active surviving rows (dim U'_p>q), write E_I=sum e'_p. Its surviving cell count times s is E_I+jq. By (4) and concavity in j of (j-1)q-d[sj-(c-a)]_+, for 1<=j<=m the total column overflow sum_l[s n_l-(c-a)]_+ is at most (j-1)q. Consequently (1) implies dim sum U'_p >= min(c-4,E_I+q). The partition-minimum generic quotient formula then gives rank sum(U'_p intersect K) >= min(c-4-q,sum e'_p), since sum over partition blocks of min(c-4-q,E_I) is at least the same minimum for the total. Here c-4-q>=0 because b>=4 and q<D<=c-b. The surviving relation space has dimension at most

    B_h = [m e + q - c + 4 - L_h]_+.                              (6)

For each fixed exception set this holds on a nonempty generic open in S, simultaneously for the finitely many exception sets. Therefore all low-rank tuples (rank<=h) lie in a finite union of linear subspaces of dimension <=B_h. No assumption that every nonzero tuple has rank at least g is made.

The following inequalities suffice for quadratic polarization injection:

    R0 <= g k-g(g-1)/2,
    B_h <= h k-h(h-1)/2 for h=0,...,g-1.                           (7)

The h=0 case says there is no nonzero tuple with zero G restriction. For 1<=h<g use (6),(7); for h>=g use (3),(7) and monotonicity of h k-h(h-1)/2 for h<=k. This weakens the earlier all-low-rank-exclusion condition, which required all B_h=0 and no row truncation. When the old conditions hold with the same m, (5)-(7) hold as well.

## 4. Exact generic one-anchor group rank

Under Section 1 hypotheses and either (4),(7) with some t,g or the first-order-only condition me<=T-k, the actual additional second/third-arm map of one group anchor has generic rank

    min(me,T)                                                     (8)

on the row residuals after all q actual first arms. This holds even if me>T. Here the group has one internal anchor (its first factor supported as the sum of these m rows); the other q-1 first-arm evaluations use the actual other extra pairs, not independent row-specific choices.

Proof of first-order exactness. The prior rotating tangent bound for j rows with distinct pair indices is

    dim sum V_p >= min(j d(s-1),c-1)+min(j(d-1),b-1),

with V_p the tangent evaluation image of the row after the anchor scalar is cut (dimension D-1). Its evaluation is injective because U_p is a direct sum. For j=1 the bound is D-1=e+k. Before the first minimum saturates, subtract j e+k: the difference is (j-1)(q-d)+min(j(d-1),b-1)-(d-1)>=0. After saturation, j>=3 gives T, while j=2 gives T-1>=2e+k by hypothesis. Thus all subsets have dimension >=min(j e+k,T). Cutting all by a common generic codimension-k tangent kernel gives exact sum rank min(me,T-k) by the partition-minimum identity (lower bound by summing min(j e,T-k) over blocks, upper by total dimension and ambient cut). Generic first-order residual dimension is w=[me-T+k]_+.

If w=0 the earlier first-order difference equations already give full column rank. Otherwise choose a generic S with basis z,w_1,...,w_k. Let W0 be the subspace of the pure-right relation R satisfying G(-,z)=0. G(y,-)=0 already holds. On (B/<y>) x (S/<z>), G has the same rank as its restriction to B x S, since it annihilates y,z. Conditions (6),(7) bound the rank strata of W0, so Section 2 gives generic v_i for which the full set of polar evaluations is injective on W0. Replace the pure right directions by (epsilon v_i,w_i). Keep all normalized polar rows and the first-order equations epsilon F_p(v_i,z)+F_p(y,w_i)=0. At epsilon=0 their matrix is injective by the witness above. A nonzero minor persists for some nonzero epsilon, where the normalized polar rows are scalar multiples of the actual mixed polar rows. Absorb epsilon into v_i. We do not require dim W0=w at the special pure-right witness.

Intersect with the generic first-order-rank open just proved (same original parameters). Then full polarization has rank w on W(L). On a generic basis of L, the k diagonal evaluations G(v_i,w_i) have rank min(k,w): these evaluations as the vector in L varies span all polar functionals; select independent ones successively, and intersect the corresponding nonzero-minor open with the basis-determinant open. Thus the first-order rank plus the diagonal quadratic rank is min(me,T-k)+min(k,w)=min(me,T). The actual equations are the previous genuine divided differences of the q rank-one pairs (y,z), (y+t'v_i,z+t'w_i). In a row, subtract the anchor first arm, divide by t', sum over the group, subtract the two anchor tangent equations, and divide by t' again. This yields G(v_i,w_i)=0 for nonzero t'. The limiting nonzero minor persists at nonzero t'. No independent fictitious polarized equations are counted in the actual Jacobian: polarization is only a device to choose a basis of L. The actual output space is of dimension T because its two scalar contractions vanish after the first arms, so (8) is also an upper bound. All ranks refer to the specified model group, not the unrestricted rank of every tensor format.

For global one-hot grouping, partition a physical rows into q balanced groups of size M or M-1, distinct pair indices within every group. With n=a/2, assign t to t mod q and its partner to (t+(n mod q or 1)) mod q. If n mod q=0 use shift 1; otherwise the two lists are consecutive residue blocks of length n. This produces balanced sizes and separates every pair. If (8) holds at m=M and M e<=T, smaller groups inherit injectivity by restricting a size-M witness with distinct pair indices (there are n>=M). Each group's actual nonzero minor is on the same common root, frame, and extra-factor variables. Their product is nonzero. Intersect with the exact generic baseline kernel open as explained in Section 1. Hence grank_C(a,b,c)<=ad+q; equality holds at the expected ceiling. This applies to a not divisible by q, without claiming all such cases.

## 5. Explicit unbalanced nonperfect infinite families

For every integer u>=0 and d in {20u+27,20u+35}, put s=3, q=(3d-5)/2, e=q+5, M=floor((4d-1)/5), h=(4d-1)-5M, a=Mq-h, b=2d, c=a+2d+1, r=ad+q. Here h=2 or 4 respectively, q is even, a is even, and 0<h<q. Exactly h groups have size M-1 and q-h have size M. We have T=a+4d-1=M(q+5)=Me. Expected slack is qT-ae=h e>0 and h e<a+T because h<M. Thus q=ceil(aD/(a+T)), r is the expected integer and the format is nonperfect. The sorted critical inequality b<=a<=c<=(b-1)(a-1) holds since d>=27 and a>=3d. The base hypotheses hold: D=3d<=a+1=c-b; d(c-1-a)=2d^2>=a+2d=c-1, as follows from a<=(4d-1)(3d-5)/10; and 2e+k<T since M>=21 and e>k. None of the axes divides r: r mod a=q, r mod b=q (a even and q<b), while 3r=c(3d-5)-h e and h e<c, so d-2<r/c<d-1.

The older low-rank exclusion inequalities, now applied LOCALLY with m=M, already imply the new stratified inequalities for t=2,g=3. Indeed gts=18<=q, ts=6<=c-a, C0=ceil(2d/M)=3, and e>=9. The largest low-rank deletion bound is zero since 6(d-2)>=b+q+2 and Me=T; here R0=b+q-2. The overflow condition follows from

    10[d(2d+1)-q-Me] = 8d^2-22d+30+h(3d+5)>0.

Finally b+q-2<=3(q-1)-3 because d>=9. Section 4 proves for ALL u>=0 in both families

    grank_C(2d, Mq-h, Mq-h+2d+1) = (Mq-h)d+q.

These are genuinely unbalanced in this orientation (a mod q=q-h !=0). Examples (b,a,c;r): (54,796,851;21530), (70,1346,1417;47160), (94,2514,2609;118226). No novelty claim relative to all prior methods or the literature. The entire family is proved mathematically, not inferred from the finite checks.

## 6. Exact unequal-group triangular transfer, including perfect cases

For perfect parameters of the rotating model, ae=qT. If a=mq+ell with 0<ell<q, then delta=T-me>0 and eta=(m+1)e-T=e-delta>0, with (q-ell)delta=ell eta. Thus one-hot independent recovery cannot be full: the large groups retain positive kernels. Equality of total budgets alone does NOT imply independent cross-group transfer.

Fix actual q extra pairs (y_i,z_i) and the actual common baseline parameters in the shared-alpha model. After all q first arms, each row has its e-dimensional residual N_p (generic exact dimension). Let P_j=direct sum N_p for group j, with m rows for a small group and m+1 for a large group. For extra i, E_ij:P_j->ann(z_i) direct sum ann(y_i) is F -> (G_j(y_i,-),G_j(-,z_i)), G_j=sum of its row forms. This is a T-dimensional target; the first arms ensure both contractions vanish. Use first-factor coefficients x_i equal to the group sum for every large group i; for small i add coefficients lambda_ij times the sums for large groups j. In the shared-alpha row model the exact remaining actual derivative equations become

    [[A,C],[0,B]],

where A is the direct sum of small diagonal maps E_ii, B the direct sum of large E_jj, and C_ij=lambda_ij E_ij. The block rank identity, valid with arbitrary ranks and redundant rows, is

    rank = rank A + rank B + rank(pi_A C|ker B).                   (9)

Proof: the output projection to the large outputs has rank rank B; its kernel on the image is im A + C(ker B) in the small outputs. Quotienting by im A proves the identity. In particular if small maps are injective and large maps surjective, the remaining transfer matrix is

    Gamma_ij=lambda_ij pi_i E_ij|ker E_jj,

from the direct sum of large kernels (each eta) to the direct sum of small cokernels (each delta). At perfect budget the two dimensions are equal. Full rank of this actual transfer matrix is necessary and sufficient for full rank within the specified triangular support class. The scalar coefficients are genuine first-factor coefficients, shared across all row residuals in the indicated group; we do not assign independent coefficients to individual basis columns or assert a generic block-rank formula from capacity alone. Formula (8) can prove the diagonal ranks in some regimes; Gamma still requires an independent proof/certificate. One may compute pi using a full left nullspace and the domain using a right nullspace of the corresponding actual matrices; the two intrinsic scalar row dependencies in E add only zero rows to Gamma.

Cluster reduction: let g0=gcd(a,q)>=2. Split a physical rows into g0 clusters of size H=a/g0, distinct pair indices in each, by the same residue construction. Use q/g0 anchors per cluster, (q-ell)/g0 small groups and ell/g0 large groups. This is possible because g0 divides ell, and H<=n. Each cluster has exact local perfect budget H e=(q/g0)T. Keep all q actual extra first arms everywhere and allow the triangular mixing only inside clusters. One representative cluster witness of full rank in (9) suffices for all clusters: a permutation of row pairs and swaps of their partners maps any pair-distinct cluster to any other, and relabeling extras permutes the common factor variables. The nonzero-minor conditions for all clusters are simultaneously satisfiable by their product on the same irreducible parameter space. The generic rotating baseline exact-kernel open then yields actual full Jacobian. A successful finite-field witness implies nonzero polynomials in characteristic zero (after clearing denominators); no finite computation at every cluster is required. This is a rigorous reduction and finite certification mechanism, NOT a proof of full Gamma rank for arbitrary dimensions. When g0=1 the general matrix identity remains true, but the pair-distinct cluster symmetry argument is not available as stated.

## 7. Executed audit and scope

Scripts `scan.py`, `verify_strata.py`, `transfer.py` and prior modular helper, raw logs included. Exact integer arithmetic and GF10007/GF10009 modular elimination, Numba/NumPy. No floating rank. `scan.py`: same bounded balanced perfect scan as the previous work, 1349 eligible oriented tuples, 1061 old condition, 1071 stratified condition, +10, 278 not certified. Unbalanced scan d=2..30, s=2..12, even a<=1500 also bounded by the column-root inequality, sorted critical, expected q, base hypotheses, M e>T-k and a mod q nonzero: 74489 eligible oriented tuples, 9319 with largest group full by new theorem, 52949 with largest group rank T but positive remaining overfull deficit (NOT certified full), others not classified. These are counts for these specified criteria, not novelty or overall conjecture coverage. 20000 arithmetic checks of the two new infinite families, all passed.

`verify_strata.py`: 16 completed group-prime tests (8 format/group-size combinations, 7 distinct formats), 1710 selected-column projection checks, 590 exception deletion checks, pure-right residual dimension total 262, mixed residual dimension total 260. Every bound, full polarization, maximal diagonal rank, actual group rank and transpose passed. Includes overfull (a,b,c;r)=(124,30,158;1896), m=4, mixed dimension65>k35, actual rank186 of216, exactly formula (8); smaller m=3 rank162. Includes balanced parameters newly satisfying stratified arithmetic but not the earlier exclusion test; low-rank exception subspaces can be nonzero. No retries in these completed runs.

Same script: eight literal paired-cluster transfer matrices (four distinct formats times two primes), all full cross ranks, complete reduced matrix and transpose verified. Formats (a,b,c;r)=(154,26,186;2046),(224,24,258;2752),(140,56,198;3960),(198,44,244;4392). Cross deficits 30,40,36,26 per prime, total264. Their cluster sizes respectively 7,7,7,11, small/large=1/1. Each is perfect and a mod q nonzero. Three additional completed representative-cluster matrices in `transfer.py` log before timeout, each GF10007: (124,30,158;1896) small/large5/4, cross120, joint1674; (160,30,196;2450) small/large4/1, cross56, joint1120; (162,40,205;3280) small/large19/1, cross57, joint4860. The exact cross/full/transpose assertions succeeded before the printed completion lines. The next larger tests did not finish within the execution limit; exclude them, and do not claim a second-prime check for these three. Thus seven distinct unbalanced perfect formats have characteristic-zero existence certificates by (9) and the common-minor lifting argument. No new dense unrestricted full tensor Jacobian was computed; the complete computed matrices are reduced actual extra-arm cluster maps on the rotating normal model. A subsequent streaming-execution request was unavailable; no further success claimed from it. The infinite-family result is mathematical and independently checked arithmetically, not based on these finite witnesses.

Remaining: uniform full Gamma theorem for arbitrary unbalanced perfect parameters; beyond the wide column-root condition and even a,b, arbitrary row pair repetitions and extra support; geometric Lean formalization and full Friedland conjecture. No new Lean/lake execution, no official checker or old repository writes. Literature priority is unverified.

Sources: Friedland https://arxiv.org/abs/0805.3777 ; exact formal target https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB0805.3777%C2%BB/TensorRank/ ; Lovett GM-MDS https://doi.org/10.1137/20M1323345 ; Yildiz-Hassibi https://arxiv.org/abs/1803.03752 ; preceding pinned repository proofs above.
