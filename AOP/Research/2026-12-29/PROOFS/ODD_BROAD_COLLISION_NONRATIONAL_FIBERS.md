# AOP broad odd-critical closure: collision dimension and nonrational quadratic fibers

Status: mathematical proof, independently audited 2026-12-30 00:21 JST (see appended audit). The same-site quotient, fixed-subspace stationarity, and one-annihilator Grassmann dominance are as established in AOP-AllFactors-OddUpper-Hessian-Uniform-Proof.md, §§2–3. This note does not claim universal AOP closure or bibliographic novelty. No H3 theorem is used, and Lean verification is future work.

## 1. Precise sectors

Work over C. Write X=P^1×Y for a Segre with Y a product of nontrivial projective spaces, n_i=d_i−1≥1, L=Σ n_i, M=∏ d_i, D=L+2. Assume M≥D^4 and
`M=tD+q+1,   t≥1, 1≤q≤L−2.`
Put `m=L−q−1≥1` and h=max_i n_i.

Then every secant of X is nondefective under either of these additional sets of hypotheses:

- **Upper odd sector:** 2q<L, h≤m, 3h≤2m+4.
- **Lower odd / perfect sector:** 2q≥L, 2h≤m+2.

In the upper sector the lower expected rank is 2t, the upper 2t+1. In the lower or perfect sector the lower expected rank is 2t+1, and the upper is 2t+2 when its room is positive (coincides with 2t+1 in the perfect case). The perfect case is included in the second sector. The separately proved graph argument covers q=L−1 when Y has at least six nontrivial factors; q=0 is immediate from the two filled common lines. This note does not rely upon either of those.

## 2. Space of legitimate quadratic jets and its differential

Let W=⊕ C^{n_i} be the L-dimensional space of free coordinates of a normalized product chart. Let H be its linear space of quadratic forms having only terms between distinct factor blocks. The full mixed-monomial map is F:W→H^*, F(v)=(v_i⊗v_j)_{i<j}. Its affine zero fiber is the union of the coordinate-block subspaces W_i=C^{n_i}, with maximum dimension h. Indeed, two nonzero blocks give a nonzero product coordinate. Its derivative is
`dF_v(w)=(w_i⊗v_j+v_i⊗w_j)_{i<j}.`
For nonzero v, the rank e(v)=rank dF_v is exactly:

- L if the support of v meets at least three blocks;
- L−1 if the support meets exactly two blocks;
- L−n_i if the support is the single block i.

Proof: In a kernel vector w, all blocks outside the support of v must vanish by pairing them with a nonzero block. For support with at least two blocks, applying a linear functional vanishing on v_i to its pair equation forces w_i=c_i v_i. The remaining equations are c_i+c_j=0 for each pair. Three or more support scalars must all vanish in characteristic zero; for exactly two there is one free scalar. For support one, w_i is arbitrary and all other blocks vanish. This proves the exact rank statements. The strata of projective v have dimensions at most L−1 for support ≥3, n_i+n_j−1 for exactly i,j, and n_i−1 for one block.

We will use the standard elementary determinantal dimension: in the space of a×b matrices, rank≤r has codimension (a−r)(b−r) if r<min(a,b). This follows by parametrizing matrices on charts with a nonzero r×r minor; the rank-r locus has dimension r(a+b−r), and smaller rank loci have no larger dimension.

## 3. Uniform quadratic-map genericity

Let Q=(Q_0,...,Q_q): W→C^{q+1} be a general tuple from H^{q+1}. It defines a rational projective map [Q]:P^{L−1}→P^q. Both sectors in §1 satisfy h≤m: this is assumed in the upper case, and follows from 2h≤m+2 in the lower case (for m=1 integer h≤1, for m≥2 one has (m+2)/2≤m).

**(a) Every affine fiber of Q has dimension ≤m.** First consider Q^{-1}(0). On W outside the fixed base union ⋃ W_i, evaluating a form at v is a nonzero linear functional on H. Thus the incidence Q(v)=0 there imposes exactly q+1 independent linear equations on the tuple of forms; its dimension is at most dim(H^{q+1})+L−(q+1)=dim(parameter)+m. The generic fiber dimension theorem gives dim Q^{-1}(0)≤m outside the base for a general tuple; inside the base the dimension is h≤m. This conclusion holds on a nonempty generic open (equivalently one can apply upper semicontinuity to the projectivized zero fibers). For any c∈C^{q+1}, take an irreducible component of the affine fiber Q^{-1}(c) of positive dimension δ. Its closure in P^L (homogenizing by x_0) is projective of dimension δ and meets the hyperplane x_0=0 in dimension δ−1. At infinity the homogenized equations Q_i(v)=c_i x_0² force Q(v)=0. The projectivized zero fiber has dimension at most m−1. Therefore δ−1≤m−1, hence δ≤m. Zero-dimensional components and empty fibers are also harmless. This proves the bound for every fiber, including special values.

**(b) Uniform differential rank for every nonzero v.** For a fixed v, varying Q varies the linear map dQ_v on the image of dF_v arbitrarily: each of the q+1 forms is a freely chosen linear functional on H^*, whose restriction to the e(v)-dimensional derivative image can be any functional. Consequently, the condition rank dQ_v≤r has codimension (q+1−r)(e(v)−r), provided r<min(q+1,e(v)). We compare this codimension with the projective dimension of its support stratum.

In the upper sector, m≥q. Take r=q−1. For support ≥3 the codimension is 2(L−q+1)=2(m+2)>L−1. For two blocks it is 2(L−q)=2(m+1)>L−1. For one block i it is 2(m+2−n_i)>n_i−1 because 3n_i≤2m+4. All applicable e(v)>r. Thus each bad incidence has dimension strictly below the entire parameter space. There is a nonempty generic open of Q's with
`rank dQ_v≥q for every v≠0.`

In the lower/perfect sector, q+1−m=2q−L+2≥2. Take r=m. For support ≥3 the codimension is (q+1−m)(q+1)≥2(q+1)>L−1. For two blocks it is (q+1−m)q≥2q≥L>L−1. For one block i it is (q+1−m)(q+1−n_i)≥2(m+2−n_i)≥2n_i>n_i−1 by 2n_i≤m+2. Again e(v)>r; all bad incidences have dimension strictly below parameter space. Therefore on a nonempty generic open
`rank dQ_v≥m+1 for every v≠0.`

These incidence estimates are over projective v (ranks invariant under scaling). They are dimension bounds for algebraic constructible sets, and the projection of the full closed bad incidence over projective v is closed; thus the generic open condition is justified. The conclusions in (a) and (b) are invariant under the output basis of Q.

## 4. Uniform coupling with an arbitrary surjective linear map

Let B: W→C^{q+1} be any surjective linear map, possibly correlated with Q. Put K=ker B, of dimension m. We analyze the actual projectivized pair on the open domain where both values are nonzero,
`Φ(v)=([Q(v)],[B(v)])`.

If a projective w has the same Φ value as v, choose its unique representative with B(w)=B(v). Then w=v+k with k∈K. The other equality means
`Q(v+k)=α Q(v), α∈C^*.`
Define the symmetric polar vector P(v,k)=Q(v+k)−Q(v)−Q(k)=dQ_k(v). The two cases:

- For α≠1, completing the square exactly gives
`Q(v+k/(1−α))=α Q(k)/(1−α)^2.`
For each fixed k and α, this is a translated affine Q fiber of dimension at most m by §3(a). Since (k,α) range over a parameter set of dimension m+1, the incidence of triples (v,k,α≠1) has dimension at most 2m+1.

- For α=1 and k≠0, the condition is the affine linear system
`dQ_k(v)=−Q(k).`
In the upper sector its solution dimension is ≤L−q by §3(b); the incidence of (v,k≠0) has dimension ≤m+L−q=2m+1. In the lower/perfect sector its solution dimension is ≤L−m−1, so incidence dimension ≤L−1. The case α=1, k=0 is precisely the original projective point.

These bounds do not assume independence of B and Q: K is an arbitrary fixed m-dimensional linear subspace, and the differential rank bounds apply uniformly to its nonzero vectors. All incidences can be restricted to the open where the two evaluation vectors are nonzero; this cannot increase dimension.

In the upper sector, for generic v the nontrivial collision fiber over v has dimension at most 2m+1−L=m−q, with a nondominant incidence contributing no generic points. The trivial solution contributes dimension zero. Normalizing B(w)=B(v) is unique on the relevant projective domain (B(v)≠0), so the dimension of the fiber of Φ over its value at a general v is ≤m−q. Since P(W) has dimension L−1, its image has dimension ≥(L−1)−(m−q)=2q, exactly the dimension of the target. Hence Φ is dominant and its differential has rank 2q generically.

In the lower/perfect sector, 2m+1≤L−1 because 2q≥L. Both nontrivial collision incidences have dimension ≤L−1, strictly below dim W=L. For generic v there is therefore no distinct projective w with the same Φ image. Thus Φ is generically one-to-one and is birational onto its irreducible image closure in characteristic zero (it is generically finite, and the separable generic degree is one). Its image has dimension L−1; its generic derivative has rank L−1, but this alone does not yet give the additional actual radial rank.

## 5. Nonrational generic quadratic fibers in the lower/perfect sector

Under 2q≥L and 2h≤m+2, a general q-tuple of H quadrics defines a smooth irreducible projective complete intersection of dimension m in P^{L−1}. Here is a direct incidence proof including the fixed base locus, not an invocation of generic full quadrics.

At a projective v supported in one block i, all forms vanish automatically. Their derivatives on the projective tangent chart range over a space of dimension L−n_i by §2; the affine derivative kills the radial v since F(v)=0. For q forms, rank≤q−1 has codimension L−n_i−q+1=m+2−n_i>n_i−1, the dimension of this block stratum, by 2n_i≤m+2. Thus a general tuple has no derivative drop at any base point.

At a projective point supported on at least two blocks, F(v)≠0. Requiring q forms to vanish gives q independent linear constraints on the tuple. Because F(v)=dF_v(v)/2, the derivative rows on the subspace dF_v(W) of dimension e(v) are then arbitrary rows vanishing on the nonzero vector F(v), i.e. arbitrary rows of dimension e(v)−1. Derivative rank on the projective tangent chart is the same as their rank (the radial direction is killed). Failure of rank q has codimension (within the vanishing constraint) e(v)−q, so total codimension e(v). For support ≥3 this is L>L−1. For support exactly two blocks i,j, e(v)=L−1, and the stratum dimension n_i+n_j−1<L−1: indeed h≤m≤L/2−1 implies at least three blocks, so n_i+n_j≤L−1. Thus these derivative-drop incidences also have strictly smaller dimension than the form parameter space. This rigorously handles every support, and all rank calculations use only the allowable mixed monomials.

Consequently for a general tuple its common projective zero scheme is smooth with derivative rank q at every point. It is nonempty because q<L−1 and the projective dimension theorem applies to q homogeneous hypersurfaces of positive degree. Its dimension is m=(L−1)−q at every point. It is locally a regular sequence of q hypersurfaces, so the associated Koszul complex gives a global resolution of its structure sheaf by sums of line bundles O(−2j), j=0,...,q. Standard projective-space cohomology vanishing of O(−2j) in intermediate degrees, and q≤L−2 (m≥1), show H^0(O_Z)=C: the term O contributes C, negative line bundles contribute no H^0, intermediate cohomology vanishes, and top projective cohomology cannot enter total degree zero since q<L−1. Hence Z is connected. Smooth connected schemes over C are irreducible here, since distinct irreducible components of a smooth scheme are disjoint (regular local rings are domains). It follows that Z is a smooth irreducible projective complete intersection.

By adjunction its canonical bundle is
`K_Z=O_Z(2q−(L−1)−1)=O_Z(2q−L).`
This exponent is nonnegative, so H^0(K_Z)≠0 (constants at exponent zero, or the restriction of a nonzero power of a hyperplane coordinate for positive exponent). Since m≥1, this implies nonrationality. One may use the birational invariance of regular top forms on smooth projective varieties directly; alternatively, a birational rational map from P^m to Z would pull back a nonzero top form to a nonzero rational top form regular at every codimension-one point (properness of Z extends the rational map at the discrete valuation rings), and therefore regular globally on the smooth normal P^m. But H^0(P^m,K)=H^0(O(−m−1))=0, a contradiction.

For a general (q+1)-tuple Q from §3 and a general target point y∈P^q, the q linear combinations of Q_i vanishing on y are a general q-tuple of H forms in the sense of the preceding open condition. To see this rigorously, over any target affine chart choose a basis of those q linear equations; varying the (q+1)-tuple gives a surjective linear map onto the space of q-tuples for each fixed y. The nonempty open smoothness condition therefore holds for a general pair (Q,y), and for general fixed Q on a nonempty open of y. The common zero scheme Z_y of those q quadrics is a smooth irreducible complete intersection of dimension m. The full projective base locus of Q has dimension at most m−1 by §3(a), so cannot be a component or all of Z_y. Removing it gives exactly the actual rational fiber of [Q] over y, a dense open in Z_y. In particular [Q] is dominant and its general fibers are nonrational smooth-projective birational types. The same argument works over an algebraic closure of the target function field, but it is sufficient to use general complex closed target points below. All these generic properties are invariant under basis change of Q, and hence are simultaneous generic open conditions on the (q+1)-plane of forms obtained via the preceding Grassmann dominance.

## 6. Connect to the actual odd tangent rank

Choose actual general t-tuples U,Z of Y points and u∈U, z∈Z. Let V be the affine ambient of Y. As proved by fixed-subspace stationarity and Grassmann dominance in the prior note, S_U=Σ T_{u_i} and S_Z=Σ T_{z_j} each arise from independent tangents; A0=S_U+span Z, B0=S_Z+span U have exact dimensions tD. At u, the second jet Q_u of A0^⊥ is a general (q+1)-plane of H quadrics, and the first jet B_u of B0^⊥ is a surjective linear map W→C^{q+1}. At z the roles are reversed: Q_z is a general quadratic plane and A_z is a surjective linear map. Every property in §§3–5 that is generic in the quadratic plane can be imposed simultaneously at both marks, by symmetry of the dominance proofs and irreducibility of the actual (U,Z) parameter space. The estimates in §4 explicitly allow any correlations with the associated linear maps.

Let Ψ(p)=([A0^⊥(p)],[B0^⊥(p)]) be the genuine rational evaluation map on Y and let S be its irreducible image closure in P^q×P^q. The leading direction map ([Q_u],[B_u]) has image closure S_u⊂S by the true path u+εv in product coordinates: after dividing each vector by ε² and ε respectively it has the displayed leading nonzero values as limits. Similarly S_z, the image closure of ([A_z],[Q_z]), is contained in S. These remain genuine shared-site limits, not unattached sample matrices.

In the upper sector §4 gives dim S_u=2q, so S is the full product. The generic differential of the actual Ψ has rank 2q in characteristic zero. For some actual p with both evaluation vectors nonzero, the tangent span at the grouped 2t points and the additional actual shared point (e0+e1,p) has dimension 2(M−q)+2q=2M by the exact quotient-rank formula. The grouped 2t rank is already 2tD by A0,B0, and these are the two critical ranks. This proves every rank by monotonicity.

In the lower/perfect sector §4 shows that both S_u and S_z are birational images of P^{L−1} and have dimension L−1. If dim S=L−1, irreducibility gives S=S_u=S_z. Compare the first projection of S to P^q via these two birational parametrizations. Via v↦([Q_u(v)],[B_u(v)]) it is the general quadratic map [Q_u]; via w↦([A_z(w)],[Q_z(w)]) it is the surjective linear projection [A_z]. Both maps are dominant (the first by §5). The two birational parametrizations over S induce a birational comparison of these fibrations over the same P^q: choose dense opens on which each parametrization is an isomorphism and intersect their image opens in S. For a general closed target point, these intersections restrict to nonempty dense opens in both irreducible fibers (preimages of those open sets are dense in the dominant sources, and the generic-fiber dimension theorem, or passage to the generic fiber, gives nonempty open intersections for general target). The fiber of the linear projection is a dense open subset of P^m. The fiber of the quadratic map is a dense open subset of the smooth nonrational Z_y from §5. Birational equivalence of these two fibers is impossible. Hence dim S≥L, and since Y has dimension L, dim S=L.

The generic differential of the actual Ψ consequently has rank L, including the additional direction beyond the exceptional-leading-image rank. At some actual p with both evaluation vectors nonzero, the odd tangent span has dimension 2(M−q)+L=(2t+1)D. This is the lower expected rank (or the full ambient in the perfect case), since its room is 2q−L≥0, less than D. The upper rank 2t+2 fills by the grouped t+1 points per e0/e1 slice: t+1 independent tangents plus t+1 generic pure lines give each slice min(M,(t+1)D)=M, simultaneously by the same independent-tuple open argument as before. Thus all ranks are nondefective.

In all of these dimension-to-differential steps the base field is characteristic zero; a rational map has generic differential rank equal to the transcendence degree of its coordinate functions, i.e. the dimension of its image.

## 7. The previously exhibited room-one infinite mixed obstruction family now covered

Let p≥5 be an odd prime and take X with two vector dimensions 4 and 2^p−6 vector dimensions 2. Remove one binary factor to use the theorem: Y has 2^p−7 vector dimensions 2 and two dimensions 4. Then
`L=2^p−1, D=2^p+1, M=2^(2^p−3).`
Fermat gives 2^p≡2 mod 2p, so (2^p−3)≡−1 mod 2p. Since 2^p≡−1 mod D, we have 2M≡1 mod D. Thus the remainder of M modulo D is (D+1)/2=2^{p−1}+1, giving
`q=2^{p−1}, m=2^{p−1}−2, 2q−L=1.`
Here h=3 and 2h≤m+2; also 2^p−3≥4(p+1) for p≥5, so M≥D^4. All the lower-sector hypotheses apply. Therefore every rank of these mixed formats is nondefective according to this theorem.

These are exactly the earlier room-one mixed families in AOP-AllFactors-ExactSplit-Obstruction-Coupling.md. At the critical lower rank s=2t+1 the room is 1; every axis has d_i≤4 and L_i=D−d_i≥d_i. The exact integer obstruction there rules out even a first pure same-sign split on every axis, binary or multiway. This theorem therefore supplies a genuinely geometric nondefectivity proof for that previously obstructed infinite family. It does not presume that the family was previously unknown in the literature.

## 8. Limitations

This method needs a binary factor, M≥D^4 (used in actual Grassmann dominance and osculating injection), and the displayed size bounds on the largest factor block in the respective sectors. It does not cover all formats, nor arbitrary mixed intermediate AOP states. The lower-sector argument does not assert that an arbitrary quadratic projection is nonrational: it proves that exact property for the generic off-block quadrics under the stated size inequalities, including their nonempty base locus. The graph-limit comparison is an argument about actual common-site evaluation images and their birational fibrations; no unverified simultaneous general position of projected blocks is used. Secondary independent audit is necessary before promoting the statement.

## Independent audit (2026-12-30 00:21 JST)
Literature lane reviewed §§2–6 and actual dependencies; PASS. Exact completed square/collision incidence, uniform affine fiber bounds via projective infinity, smooth mixed-quadric CI including fixed base strata, Koszul connectedness and smooth irreducibility, adjunction regular top-form nonrationality, generic projective fiber birational contradiction, actual common-site derivative and critical integer arithmetic. The room-one family congruence and no-same-sign-first-split conditions verified. This proves the *displayed* upper/lower sectors and the exact earlier infinite nonbinary room-one obstruction family. It does not prove AOP generally. Lean verification remains unperformed. The Hessian space dimension≥q+1 follows because max block h≤m implies remaining dimension L−h≥q+1, so enough cross monomials exist.
