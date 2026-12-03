# Compatible multi-mark Hessian incidence for Friedland's conjecture

2026-12-03 JST. Offline continuation of JOINT_HESSIAN_20261203. Partial mathematical result over C, not a proof of the full conjecture or a literature-priority claim. All new geometric statements and their hypotheses are given below. The Lean arithmetic supplement is uncompiled and does not formalize the geometry.

## 1. Setup and preceding bounds

Write E=A⊗B⊗C, dimensions a,b,c, N=abc, d=a+b+c−2. For r general nonzero marked triples let S_r be the span of the affine Segre tangent spaces, K_r=S_r^⊥, f(r)=dim S_r, k_r=N−f(r), and p_r=f(r)−f(r−1). Assume r≥max(a,b,c). Over C, the generic rank is the first r with k_r=0, by the differential rank theorem for the sum-of-rank-one-tensors parametrization. We do not assume any earlier r is nondefective.

If K_r≠0, choose H generally in K_r over general marks. At mark i the three contraction matrices P_i=H(−,−,z_i), Q_i=H(−,y_i,−), R_i=H(x_i,−,−) form a symmetric Hessian with zero diagonal blocks, on spaces of dimensions α=a−1, β=b−1, γ=c−1. All three contractions annihilate the marked directions in their respective variables. Its rank is at most p_r−1: fix r−1 marks, project evaluation onto K_(r−1)^*, and differentiate the identity Jv=0 for a local section v of the constant-rank kernel of the evaluation derivative J. Pairing with H in the cokernel gives Hess_H v=0. The radial vector (x_i,0,0) also lies in the Hessian kernel but not in ker J, since the new general rank-one point has nonzero image in E/S_(r−1). Hence the rank estimate. Each label satisfies it on a common nonempty open set. See the preceding Joint Hessian note for the single-mark arguments.

Put D=α+β+γ and d_i=(α,β,γ). For symmetric matrices of exact rank h with these three zero diagonal blocks, define

    t_i=min(d_i,floor(h/2)),
    B(h)=sum_i [d_i t_i+t_i(h−t_i)−t_i(t_i+1)/2]−h(h−1)/2.

If sum t_i<h the stratum is empty (code returns −1). The dimension estimate follows by writing S=F^T F for a surjection F onto a nondegenerate symmetric h-space, choosing its three totally isotropic images and subtracting the free orthogonal group orbit. The isotropic k-plane dimension is k(h−k)−k(k+1)/2 (independent isotropy equations on the Grassmannian), and choosing the map from a d_i-space onto it has dimension d_i k. This total increases with k up to t_i. For rank ≤h use B_≤h=max B(j) over nonempty strata with j≤h, including rank zero if needed. A nonzero candidate Hessian excludes the zero stratum. No monotonicity of B is assumed.

## 2. Uniform matrix min-rank and generic independence

For dimensions u,v define λ(u,v;r)=min{j in [1,min(u,v)]:j(u+v−j)>r}. If this set is empty there is no nonzero u×v bilinear form vanishing on r general paired evaluations. Indeed the projective determinantal rank-j variety has dimension j(u+v−j)−1, and a nonzero bilinear form imposes one codimension condition on a general pair. Incidence with r independent pairs excludes every stratum with j(u+v−j)≤r. This is a characteristic-zero dimension argument, not a claim about arbitrary finite-field samples.

Use λ_A=λ(b,c;r), λ_B=λ(a,c;r), λ_C=λ(a,b;r). Every nonzero contraction of H on one factor, at any vector or linear combination of vectors, vanishes on all r marked pairs of the other two factors; thus it has rank at least the respective λ. If one λ does not exist then K_r=0, since all contractions on that axis must vanish. In particular every nonzero H has all flattening ranks at least min λ (take a nonzero contraction on another axis). For general marks and general H in K_r, every marked contraction is nonzero, and any t≤min λ selected marked vectors give independent contraction matrices on each axis. At a fixed mark, any k≤min λ of the mixed vectors formed by evaluating one nonzero contraction on distinct other marked factors are independent as well. To justify the quantifier: on the open locus where K_r has its generic dimension, the family of its nonzero elements is an irreducible vector bundle with its zero section removed. Ranks have generic maximal values and are invariant under the relevant label permutations (permutations fixing the distinguished labels when necessary). As the r marked factors span their respective spaces, there exists an independent subset of the required size for each relevant nonzero linear map. By permutation symmetry every fixed subset has maximal rank on a dense open. Finitely many such requirements hold simultaneously. These arguments apply to the actual family of annihilators, not to arbitrary independent contraction matrices.

## 3. Three simultaneous spaces of bilinear equations

Lemma 1. Let L⊂X*⊗Y* be a k-dimensional space of matrices, all nonzero elements of rank ≥λ. On the stratum of x∈X where evaluation L→Y*, M↦M(x,−), has rank j<k, the codimension is at least max(0,λ−j). Indeed the incidence (x,[M]) with M(x,−)=0 has dimension at most dim X−λ+k−1; the fiber over such x has dimension k−j−1. Consequently the common zero locus of all L on X×Y has codimension at least min(k,λ): over rank j<k the total codimension is at least j+max(0,λ−j), and over rank k it is k.

Lemma 2. Suppose three spaces of t bilinear forms P on X×Y, Q on X×Z, R on Y×Z have nonzero minimum ranks at least 2t, t, 3t, respectively. Their common zero locus in X×Y×Z has codimension ≥3t. Stratify x by evaluation ranks p,q in P,Q. The P,Q equations constrain y,z to subspaces of codimensions p,q. If p<t, the codimension of the x-stratum is at least 2t−p. If p=t but q<t, it is at least t−q. If p=q=t the cost is already 2t. Thus the total cost before R is at least 2t in every stratum. Restricting any nonzero R matrix to those y,z subspaces drops its rank by at most p+q≤2t, so it retains rank ≥t and the space of restricted matrices still has dimension t. Lemma 1 gives an additional t codimension. Axis names can be permuted. In particular if the three λ sorted increasingly satisfy λ_(1)≥t, λ_(2)≥2t, λ_(3)≥3t, the first t marked contractions in each direction give 3t bilinear equations imposing at least 3t codimension on each further triple. They are independent spaces by Section 2. This estimates the entire common zero locus, including all exceptional rank strata, not just its generic x fiber.

## 4. Compatibility of Hessians and the orbit subtraction

Fix 2≤t<min(a,b,c) satisfying the preceding three inequalities and assume K_r≠0. The first t marked triples are independent in each factor. Fix their vectors, using independent changes of basis to take them to the first t coordinate vectors. The remaining r−t triples are still general. Consider the t Hessians of a general H at these marks; each has rank ≤h=p_r−1. For i=2,...,t, compatibility with earlier Hessians specifies the following three lists of covectors, one per earlier j<i:

    H(−,y_i,z_j), H(x_j,−,z_i), H(x_i,y_j,−).

Each list has i−1 independent members by Section 2. In fact both possible orders in the mixed covectors are specified by previous Hessians; Section 5 will strengthen the bound by using both.

Orbit lemma. In a d-dimensional vector space V with a fixed t-dimensional subspace M, the pointwise stabilizer of M acts on an ordered list of covectors of span rank s. Its orbit has dimension s(d−t). Proof: choose coordinates V=M⊕U and keep the restrictions on M fixed. After discarding dependent covectors, write their coefficient matrix [L_M L_U] with s independent rows. Transformations fixing M pointwise send L_U to L_M T+L_U G, G∈GL(U), T arbitrary. Modulo im L_M the columns of L_U span the entire quotient C^s/im L_M, so the GL(U) orbit in that quotient is the open set of surjections. The arbitrary lifts are supplied by T. The dimension is (s−rank L_M)(d−t)+rank L_M(d−t)=s(d−t). Dependent covectors carry no additional information. The lemma also applies when the full lists include zero or dependent entries.

For the i-th candidate Hessian, project onto its covectors shared with the previous ones. The rank≤h Hessian variety has dimension ≤B_≤h. Restrict to the constructible locus with the required overlap ranks, invariant under the three independent stabilizers of all t fixed vectors. The orbit of the prescribed overlap lists has dimension at least (i−1)(a+b+c−3t). For any fiber of this projection over a list of the required rank, its translates over the orbit are isomorphic; the dimension of the preimage of the orbit is at least the fiber dimension plus the orbit dimension. Thus that fiber has dimension ≤B_≤h−(i−1)(a+b+c−3t). This argument does not assume the projection is dominant or that all fibers are of generic dimension. Iterating the fiber bound proves that the compatible t-tuples have dimension at most

    t B_≤h − O_basic,
    O_basic=t(t−1)(a+b+c−3t)/2.

We can also impose the min-rank and independence properties of Section 2 on the resulting tuples; they are constructible rank conditions (minimum rank can be expressed by projective incidence), and restricting only decreases dimension. Each remaining mark must satisfy the three spaces of t equations from Section 3. Projectivizing the tuple by common scalar (nonzero Hessians) subtracts one dimension. Its incidence with r−t independent triples has dimension at most

    t B_≤h − O_basic − 1 +(r−t)(a+b+c−3t).

The space of r−t triples has dimension (r−t)(a+b+c). Because a general tuple of remaining marks must be in the projection if K_r is nonzero generically, the resulting necessary inequality is

    t B_≤h − O_basic > 3t(r−t),
    2 B_≤h > 6(r−t)+(t−1)(a+b+c−3t).

This is the basic compatible-Hessian bound. Compared with the preceding single-mark bound B_≤h>3(r−1), its right-hand threshold for B increases by (t−1)(a+b+c−3t−6)/2. The overlap subtraction is the essential new ingredient. It uses only necessary compatibility; there can be further constraints not counted here.

## 5. Doubled overlaps: a uniform sufficient test

At a distinguished mark i consider the two matrices P,Q with common factor X of dimension x after quotienting out its marked line, and other dimensions y,z (these are α,β,γ in some order). Let their min-rank lower bounds be λ_P,λ_Q from Section 2, and l=min(λ_P,λ_Q), m=max(λ_P,λ_Q), L=2x+y+z. Consider a list of k other labels. We want the 2k mixed covectors P(−,y_j), Q(−,z_j) in X* to be independent.

For each k from 1 through some k0 suppose, writing w=2k−2 and M=r−k, that

    w<l, w<x, M≥L,
    m(M−L) ≥ w(M+x−w).                                      (D)

Then all lists of size k≤k0 have independent 2k covectors on the generic annihilator family. Proof by induction: if k were the first failure, fix k−1 other labels and their span W of dimension w in X*. Generic ranks are identical by label symmetry, so for every remaining label its two covectors are dependent modulo W. Each of the two images is nonzero modulo W on a dense open, since each matrix has rank>w and the marked vectors span its other factor; the selected k−1 labels already have their images in W, and symmetry of the other labels gives the claim simultaneously. Fix the distinguished and k−1 selected marks. Allow the two matrices and W to vary freely under these necessary conditions, which enlarges the candidate space. If j is the larger of the two ranks, j≥m and its affine matrix-pair parameter dimension is at most jL (sum the two determinantal dimensions, dropping the negative quadratic terms). W varies in a Grassmannian of dimension w(x−w). Common scalar projectivization costs one dimension. For each of the M other projected triples, both covectors modulo W are nonzero and collinear. If the quotient image dimensions are p',q', the dimension of the nonzero collinear pairs in their product is ≤min(p',q')+1; hence the codimension is at least max(p',q')−1≥j−w−1. The scalar P(x_j,y_j)=0 adds one independent condition in x_j because P(−,y_j) is nonzero. Thus the total codimension per remaining triple is at least j−w. Condition (D) implies

    M(j−w) ≥ jL+w(x−w).

Indeed j≥m and M−L≥0. The projective incidence dimension is therefore strictly less than that of the M general projected triples, contradiction. There are finitely many ranks and labels; the argument applies to the generic family. The two projected matrix ranks used here equal their unquotiented marked contraction ranks because the corresponding marked vectors are annihilated. QED.

Let k_i^* denote the length of the initial interval of valid tests (D) on axis i, up to t−1. For an overlap with k prior labels the rank of the full 2k-vector list on that axis is at least max(k,2 min(k,k_i^*)). The first lower bound uses Section 2, the second uses an independent subset. Replace O_basic in Section 4 with

    O = sum_i (a_i−t) sum_{k=1}^{t−1} max(k,2 min(k,k_i^*)),
    a_i=(a,b,c).

The same orbit proof gives the strengthened inequality

    t B_≤h > 3t(r−t)+O.                                    (C)

If all three k_i^*≥t−1, O=t(t−1)(a+b+c−3t). In that case B_≤h>3(r−t)+(t−1)(a+b+c−3t). When the sufficient doubled test fails we do not assert doubled independence; the weaker bound remains valid. No claim is made that (D) is necessary.

## 6. Conditional last-term completion and one new certificate

Let r0=ceil(N/d) and r0≥max(a,b,c), as holds for the ordered critical range 4≤a≤b≤c<(a−1)(b−1). Take the maximum lower bound T on p_r from (C) for valid t and from the preceding single-mark estimates. If all Hessian ranks are excluded then K_r=0 directly; otherwise use T=minimal allowed Hessian rank+1 (combined by maximum with other valid bounds). The arithmetic code uses the least j with B(j)>floor((3t(r−t)+O)/t), since a nonzero actual tuple with all ranks ≤h requires B_≤h to exceed this threshold. This equivalence does not require B monotone. If k_(r0−1)≤T, then K_r0 must vanish: otherwise p_r0≥T≥k_(r0−1) but p_r0<k_(r0−1). This is a conditional completion theorem, not a solution of all formats.

Example (a,b,c)=(16,17,34), r0=143, d=65, N=9248. At r=143 the sorted λ are 3,4,6. For t=2 the doubled-overlap tests hold on every axis, O=122 and 3(r−t)+O/t=484. The preceding bound is T=16; the combined bound now is 19. Exact rank certificates over GF(1009) and GF(1013) exhibit 142 tangents spanning dimension 9230=142·65, so k_142=18 over C generically, by lifting their nonzero minors and the dimension upper bound. Hence the generic complex rank is 143. This is a proof via the new bridge, not a claim that this format was previously unknown in the literature. The finite-field computations prove the independence of the first 142 tangents; the complex geometric theorem completes the last term.

## 7. Executed computations, limitations and reproducibility

`scan.py` enumerates 4≤a≤35, a≤b≤45, b≤c≤min(90,(a−1)(b−1)−1), at expected r. It evaluates the previous valid single-mark estimates (including joint rank inequalities and the parity condition), the new basic and refined bounds. 48,314 formats, 207 excluded by a rank-budget test, 26,125 eligible for t≥2; 17,381 improved by the basic theorem, 24,214 by the refined theorem; 7,741 old conditional candidates vs 8,278 combined, a gain of 537. A candidate here only means N−(r−1)d≤T; full generic independence of r−1 tangents is not established for the whole list. These are bounded-range statistics, not proportions of solved cases or progress percentages for the universal conjecture. Results are in scan.log and scan.json. The maximum improvement in this range is 7.

`certify.py` constructs exact reduced tangent matrices. First eliminate the independent scalar evaluations on the A×B slices (rank r*c for the supplied number of marks); evaluate the remaining two tangent directions on their common kernel. The rank of the resulting Q plus r*c equals the original tangent rank. The rank solver uses modular Schur complements with blocks of at most 128 columns. The BLAS products use float64 only for exact integer dot products: residues are between 0 and p−1 and every intermediate absolute sum is ≤256(p−1)^2<2^53. The integer conversion is exact; the code checks integrality and the inverse of every pivot block. A singular block triggers an exact scalar pivot or deletion of all-zero columns. It is not approximate numerical rank estimation. The solver matched ordinary modular elimination on 42 regression matrices (including rank deficient cases). Two 4402×4420 reduced matrices at (16,17,34), one per prime, had rank 4402, yielding total rank 9230. Original coordinate factors are saved in .npz files. Replay reverses both marks and coordinates to use different pivot choices. Finite-field rank witnesses transfer as lower bounds to C; no sampled rank defect is used to infer a characteristic-zero upper bound.

The new bounds still do not close every format: for example, for 60³, the dimension-count residual before r0 is 86, whereas T=53 (see actual calculation in examples.log). More generally the method only gives a sufficient last-step condition and does not show that all residuals satisfy it. The next major obstruction is controlling the dimensions of compatible Hessian tuples beyond the overlap orbit count, or proving a general final-term construction without a small residual hypothesis. There has been no full Friedland proof or official Lean submission. No GitHub communication. No new web literature search. The original sources used throughout this continuation are Friedland, arXiv:0805.3777, and the preceding Joint Hessian and Increment Projection research notes; the prior bounds and standard dimension facts are restated as needed above.
