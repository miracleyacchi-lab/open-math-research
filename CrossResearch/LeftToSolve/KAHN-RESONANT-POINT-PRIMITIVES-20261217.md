# Kahn: explicit homogeneous primitives at resonant circuit points; endpoint scalar and skew-inverse closure

2026-12-17 JST. New partial paper results. No full arbitrary-order/characteristic proof, no Lean verification, no claim of historical priority. This is a continuation of the geometric nonresonance proof, with a direct local computation instead of division by a resonant Euler weight.

## 1. Sources and assumptions

- KAHN-GEOMETRIC-NONRESONANCE-LOCAL-CONDUCTOR-20261217.md, current blob b4ec70ad3ed718ac44874f23f04a7d8ab7e4e648: the earlier weighted logarithmic complexes, residue extraction, large-characteristic theorem p>=2n-3, and endpoint reduction p=2n-5 to an inverse with exactly one zero in each row and column. The arguments below use the geometric part of that proof, not the earlier fixed-order Kahn proofs.
- Original conjecture https://www.openproblemgarden.org/op/the_permanent_conjecture ; formal root https://lefttosolve.com/p/opg-the-permanent-conjecture ; reduced target https://lefttosolve.com/p/opg-the-permanent-conjecture.R2.H2 . The root page fetched in this run still describes an open problem. No official proof submission is made.
- Cinna Davis / OpenAI Codex, A logarithmic period for the Saxton–Yu permanent conjecture, 14 Dec 2026, https://itsdavis.com/solved-conjectures/results/saxton-yu/proof/ and https://itsdavis.com/solved-conjectures/results/saxton-yu/audit/ . Credit that work for the logarithmic-period strategy. It claims characteristic zero only, with internal AI review but no external refereeing/Lean formalization.
- Ruizhen Liu, Vanishing theorems on wonderful varieties, arXiv:2511.00696v1, 1 Nov 2025, https://arxiv.org/html/2511.00696v1 . Rechecked the characteristic-independent Theorem A and Corollary 4.11, including its paragraph about arbitrary building sets. We use higher acyclicity of the untwisted logarithmic sheaves on the minimal wonderful model and generation of global log forms by wedges of dlog ratios. We do NOT assume untwisted acyclicity extends to arbitrary rounded twists, and we do not identify the full algebraic de Rham cohomology of an open complement with its logarithmic compactification in characteristic p.
- The methodological transfer from the Friedland work is local quotient elimination followed by a checked global gluing step. No arithmetic tensor geometry theorem or unverified Friedland endpoint is assumed. The previous minimum-order correction (doubled permanent rank n-1 for a minimum-order counterexample) remains in force; no vacuous larger-deficit strata are pursued.

Targeted literature checks did not establish historical novelty of the new local primitive formula or its endpoint consequence.

## 2. Exact homogeneous primitive map over a field

Let d>=2, F a field of characteristic p>=3, S=F[z_1,...,z_d] with its ordinary grading, ell=sum z_i. For m>=0 define the linear functional on S_m
    Lambda_m(z^e)=prod_i e_i!,
extended linearly. Factorials are integers mapped to F; in particular an exponent >=p gives zero. In degree -1 take S_{-1}=0.

For i<j define D_ij:S_(m-1)->S_m by
    D_ij(H)=(z_j-z_i)H+z_i z_j(partial_i H-partial_j H).

Theorem A. If 0<=m<(d-1)(p-1), then
    sum_(i<j) im(D_ij) = ker Lambda_m,
and Lambda_m is nonzero. In characteristic zero the same equality holds for every m>=0.

Proof. For each monomial z^b of degree m-1,
    D_ij(z^b)=(b_i+1)z^(b+unit_j)-(b_j+1)z^(b+unit_i).
The two weighted factorial evaluations are identical as integers. Thus all images lie in ker Lambda_m.

To prove codimension one, denote the class of z^e in the quotient by [e]. For each transfer of one exponent unit from j to i (e_j>0), the relation is
    (e_i+1)[e] = e_j[e+unit_i-unit_j].
In characteristic zero all transfers connect the monomials of degree m with nonzero coefficients, giving dimension <=1 and equality by Lambda_m.

In characteristic p write e_i=p a_i+r_i with a_i>=0 and 0<=r_i<p. Within each fixed vector a, the bounded residue vectors r of total m-p sum a_i are connected by unit transfers which keep a fixed, because any two bounded vectors of the same sum can be transformed by transferring from a coordinate above its target to a coordinate below its target. All coefficients of these transfers are nonzero. If a!=0, choose i with a_i>=1. The total residue weight is <=m<(d-1)(p-1), so there exists a residue vector of that weight with r_i=0 and some other r_j<p-1: distribute the weight among the other d-1 coordinates. At that vector the transfer from i to j has e_i=0 in F and e_j+1!=0 in F. The relation kills its monomial class. Connectivity kills every monomial in that block. In the block a=0 all transfers connect the bounded monomials; at least one exists since m<d(p-1)+1. Each has nonzero Lambda_m. The quotient therefore has exactly one dimension, proving the equality. The m=0 assertion is immediate. QED.

Geometric interpretation. Let vol=dz_1 wedge ... wedge dz_d and, for H homogeneous of degree m-1, let
    V_ij=z_i z_j H(partial_i-partial_j).
This polynomial vector field is tangent to each z_a=0 and to ell=0 (indeed V_ij ell=0). Its divergence is D_ij(H). Ordinary Cartan differentiation on rational forms gives
    d(i_(V_ij)(vol/ell))=D_ij(H) vol/ell.
Thus if Lambda_m(F)=0 there is an explicit homogeneous primitive of F vol/ell using vector fields tangent to all d+1 hyperplanes. The normal Euler weight of both the top form and its primitive is m+d-1. Their pullbacks to the blowup of the origin have that order in the logarithmic frame along the exceptional divisor. Along each strict transform of z_a=0 the primitive belongs to Omega^(d-1)(log boundary)(-strict transform): contraction by a logarithmic tangent vector field preserves the vanishing of vol/ell in the log frame. This divisibility is important; a coordinate Euler vector field not tangent to the other hyperplanes would not suffice.

## 3. A local-to-global criterion for isolated resonant circuit points

We recall the precise setting of the previous geometric argument. Let A be invertible n-by-n, d=n-1, homogeneous coordinate forms y_i and column forms l_j=sum_i A_ij y_i. Put
    omega = wedge_(i != h) dlog(y_i/y_h)
for a fixed chart index h (different choices change at most sign). Use either
    Phi=prod_j l_j^2 / prod_i y_i^2,
or, for one designated column j0 and coordinate h0,
    Phi'=prod_j l_j^2 / (l_j0 y_h0 prod_(i != h0) y_i^2).
The latter means the weight of column j0 and coordinate h0 is one and all other weights two. Equivalently the numerator is the product of the corresponding 2n or 2n-1 labeled column factors and the denominator the corresponding weighted coordinate product. We only use these two weight choices for global permanent extraction.

On the minimal wonderful compactification X of the arrangement of the two bases, with reduced SNC boundary E_G, let
    m_G=ord_EG Phi or Phi',
    b0_G=ord_EG omega in the logarithmic top frame=r-s,
    b_G=min(m_G,b0_G),
where r is the flat codimension and s the number of containing coordinate hyperplanes. Let K(a)^q=Omega_X^q(log E) tensor O_X(-sum a_G E_G), regarded as a complex with ordinary d. These sheaves are subspaces of rational forms, and d preserves them in SNC coordinates.

The inclusion K(a)->K(a-unit_G) is a quasi-isomorphism if a_G-1 is nonzero in F: on the quotient, contraction by the normal logarithmic Euler field gives a homotopy after division by that weight, by Cartan's formula. Call G resonant if some positive multiple of p is in [b_G,m_G-1] (when m_G<=b_G the interval is empty). For this terminology we assume that 0 is not in any interval; this is automatic for the symmetric Phi, and for Phi' after ruling out a tight proper coordinate flat as in Section 5. More generally a zero weight must also be treated as an obstruction, not ignored.

A *circuit point* here means a projective point P at which exactly d column hyperplanes and exactly one coordinate hyperplane vanish, and their d+1 normals have a unique dependency using all d+1. Their local arrangement in affine dimension d is a central arrangement of d+1 hyperplanes with every d independent. The corresponding flat is irreducible. The minimal wonderful model is just the blowup of P in a sufficiently small Zariski neighborhood of P: all proper subfamilies of the containing normals are independent, so there is no other proper irreducible flat through P of rank>=2. Remove the finitely many arrangement hyperplanes and blowup centers not containing P. Thus the entire exceptional divisor over P lies in an open where the only other boundary divisors are the strict transforms of those d+1 hyperplanes.

Choose an affine chart l_j=1 at such a point, where j is the one column hyperplane not through P. Write V=A^(-1). Then y_a/l_j=V_(j,a)+sum_(k!=j) V_(k,a) (l_k/l_j). Let i be the unique zero coordinate at P. The point condition gives V_(j,i)=0 and V_(j,a)!=0 for a!=i; the full-circuit condition gives V_(k,i)!=0 for every k!=j. Set
    z_k=V_(k,i) l_k/l_j  (k!=j),
    B_(a,k)=V_(k,a)/(V_(k,i) V_(j,a))  (a!=i,k!=j).
Then y_i/l_j=ell=sum_(k!=j) z_k and, up to a fixed nonzero scalar (the determinant of the linear coordinate change and products of the nonzero constants),
    omega = G(z) vol/ell,
    G(z)=prod_(a!=i) (1+sum_(k!=j) B_(a,k) z_k)^(-1).
This follows by transforming the homogeneous projective volume form divided by prod y_i into the l_j=1 chart; in that chart the numerator determinant is a nonzero constant. G is regular at the origin. Let G_m be its homogeneous Taylor term of degree m. This is a formal polynomial coefficient extraction, valid over F since all denominators have constant term one. The order in the log frame along the exceptional divisor of G_m vol/ell is at least d-1+m. In particular b0_P=d-1.

Theorem B (sufficient local scalar criterion). Assume char p>=5, every obstruction to the stepwise logarithmic contraction is at a circuit point, and there is no zero weight interval. At each such point P and each resonant integer k divisible by p with d-1<=k<m_P, require
    0<=m=k-d+1<(d-1)(p-1),  Lambda_m(G_m)=0.             (*)
Then Kahn's permanent conclusion holds for A, using the selected Phi or Phi'. There is no assertion of necessity of (*) for the full conjecture.

Proof of the gluing step. For every circuit point P and each homogeneous term of omega of weight k=d-1,...,m_P-1, construct a primitive on the neighborhood just described. If k is nonzero in F use ordinary homogeneous Euler contraction divided by k. The Euler field is tangent to all d+1 hyperplanes. If k is zero in F, use Theorem A and (*) to find a sum of tangent-vector-field primitives. Each primitive is logarithmic and has order >=k along the exceptional divisor; it vanishes in the log frame along each strict column hyperplane. At the single coordinate hyperplane its log order is >=0. These are at least the b weights there: a strict column-only hyperplane has b=1 for both choices of Phi, and the coordinate-only hyperplane has nonpositive b. Consequently every primitive is a section of K(b)^(d-1) on this neighborhood. (The strict column hyperplanes and single coordinate hyperplane at the circuit point are distinct because the unique dependency uses all d+1 normals.) The homogeneous terms are actual rational forms with denominator ell and polynomial numerators, so no infinite sum of primitives is used. Subtract the derivative of their finite sum from omega. The Taylor remainder of G has the required order along the blowup exceptional divisor. The resulting top form still satisfies all strict-transform b weights; we do NOT claim that it has the stricter m weights along those strict transforms.

Define a new integer tuple c by c_P=m_P at every resonant circuit point and c_G=b_G elsewhere. Then K(m)->K(c) is a quasi-isomorphism by the nonresonant steps on all other components. The quotient complex K(b)/K(c) is supported on the union of the resonant exceptional divisors. They are pairwise disjoint (distinct projective points have disjoint exceptional fibers), and each has the neighborhood above. On each neighborhood the class of omega in K(b) is represented by the corrected top form, which lies in K(c). Its image in the quotient hypercohomology is zero on that neighborhood. For a complex of sheaves supported on a closed set, hypercohomology is unchanged upon restriction to an open containing the closed set: the sheaves are pushforwards from the closed support, or use restriction to an open disjoint from the support on the complement. Here the support is a finite disjoint union, so vanishing on the separate neighborhoods suffices. The image of the class of omega in H^d(K(b)/K(c)) is therefore zero globally. The long exact sequence of hypercohomology lifts it to H^d(K(c)), and the quasi-isomorphism lifts further to H^d(K(m)). This is a global lifting proof, not an inference from mere vanishing of local Cartier cohomology sheaves.

By multiplication by the chosen rational function, the terms of K(m) are individually isomorphic to the untwisted logarithmic sheaves. Liu's Theorem A and Corollary 4.11 give their higher acyclicity on the minimal wonderful model. Thus the lifted top class is represented by Phi eta or Phi' eta with eta a global log top form, a linear combination of wedges of dlog ratios. On the affine open arrangement complement U the original class and this form differ by an exact form: affineness gives the global-section computation on U. The formal iterated Laurent residue in the coordinate chart (take chart h0 for Phi') vanishes on exact forms over every characteristic, as coefficient extraction of a derivative at exponent -1 is zero. Since the residue of omega is 1, some log wedge yields a nonzero residue (adjust sign if needed).

For completeness, a wedge using |I| coordinate forms (excluding the chart coordinate) and |J| column forms has |I|+|J|=n-1; its numerator is a constant determinant and its denominator removes one factor of each used coordinate/column equation. For Phi the resulting polynomial coefficient has coordinate exponents 1+1_I on nonchart coordinates and exponent 2 on the chart coordinate. For Phi' the same holds on the nonchart coordinates and the chart exponent is 1. In each case all exponents are 1 or 2, and the numerator is a product of labeled column factors used at most twice. Differentiate once in every coordinate whose target exponent is 2. The squarefree coefficient of the differentiated polynomial is 2^(number of derivatives) times the nonzero coefficient. The product rule expands into products of n labeled column factors, so at least one nonzero maximal permanent exists. This verifies the bridge also for the reduced weights. QED.

## 4. Transpose symmetry of the local scalar

For a d-by-d matrix B, put
    G_m(B;z)=[degree m] prod_a (1+sum_k B_(a,k) z_k)^(-1),
    S_m(B)=Lambda_m(G_m(B;z)).
For any field, including finite characteristic, these are polynomials in B with integer coefficients mapped to the field. They satisfy
    S_m(B^T)=S_m(B),   S_m(-B)=(-1)^m S_m(B).            (**)

Proof: the expansion is indexed by nonnegative integer matrices E=(e_ak) of total sum m. Put r_a=sum_k e_ak and c_k=sum_a e_ak. Its contribution to S_m is
    (-1)^m (prod_a r_a!)(prod_k c_k!)/(prod_(a,k) e_ak!) prod_(a,k) B_(a,k)^(e_ak).
Here the displayed rational-looking factor is an INTEGER: it is the product of the row multinomial coefficients and the column factorials. Prove the identity over the integers before reducing mod p; no division by a possibly zero factorial in F is used. Transposing E exchanges row and column factorials and gives the same sum. Homogeneity proves the second identity. QED.

In particular S_m(B)=0 for odd m and skew-symmetric B in characteristic !=2. More generally the same follows if B is taken to -B by row/column permutations and transpose, since the formula is separately row- and column-permutation invariant.

## 5. Application to the exact endpoint p=2n-5

Let n>=5 and p=2n-5 be prime. Previous nonresonance theorem proves all orders m<=n-1 in this characteristic, since p>=2m-3. If A has a tight proper coordinate flat (r=s=c), A is block triangular after permutations with invertible smaller diagonal blocks. By the previous theorem select nonzero doubled permanents in the blocks; their product is the permanent of the corresponding block triangular column selection. Thus assume there is no tight proper coordinate flat.

For the symmetric weight, the previous irreducible-flat estimate gives that every resonance must have (r,c,s)=(n-1,n-1,1). Indeed m_G=2(c-s)<=2n-4, and the first positive multiple p requires c-s>=n-2. Such a flat is exactly a circuit point as in Section 3: its n normal vectors have a unique full dependency. Equivalently the zero V_(j,i) in the inverse is isolated, meaning it is the only zero in its row j and column i. The proof of this equivalence is that P is the point with all l_k zero except l_j, whose coordinates are row j of V; the coordinate normal y_i expands in the d remaining l_k with all coefficients nonzero precisely when the inverse zero is unique in its column.

If these isolated zeros do not cover all rows and columns, choose omitted column j0 and reduced coordinate h0 not occupied by any isolated zero. Use Phi'. At a flat the weight becomes
    m'_G=2(c-s)-1_(l_j0 contains G)+1_(y_h0 contains G).
At r=s, no tight flat implies c<=s-1 and m'_G<=-1, so zero weight is not crossed. At a non-endpoint positive irreducible flat, m'_G<=2(n-3)+1=p (rank-one cases also <=p); no positive p is crossed. At an endpoint point both j0 differs from its omitted column and h0 differs from its zero coordinate, so m'_G=2n-5=p. Hence no resonance and the previous proof applies. This reproduces the earlier reduction; it is not claimed as new.

In the remaining case permute rows/columns so the isolated zeros of V are exactly the diagonal, with all off-diagonal entries nonzero. For each i define the (n-1)-by-(n-1) matrix
    B^(i)_(a,k)=V_(k,a)/(V_(k,i) V_(i,a))    (a,k != i),
and the explicit scalar
    sigma_i=S_(n-3)(B^(i)).

Theorem C (new endpoint criterion). If any sigma_i=0 then Kahn holds for A at p=2n-5. In particular it holds at this endpoint for every A whose inverse, after row/column permutations and nonzero diagonal scalings, is skew-symmetric.

Proof. Choose j0=h0=i for the reduced weights Phi'. For all endpoint circuit points except i, the removed column is present and the reduced coordinate is not zero, giving m'=p. At the point i the removed column is absent and the reduced coordinate vanishes, giving m'=2n-3=p+2. Every other flat remains nonresonant by the bounds in the preceding paragraph, including r=s (zero weight). There is thus exactly one resonant point, with b=d-1=n-2. The only multiple of p in [b,p+1] is p. Its homogeneous degree is m=p-d+1=n-3, which meets the hypothesis of Theorem A. Criterion (*) is exactly sigma_i=0. Theorem B proves the conclusion.

For the skew case, scaling and permuting rows/columns preserves the original permanent selection property (multiply by nonzero scalars and relabel), so normalize V to skew-symmetric. If additional zeros prevent the isolated matching, the previous nonresonant proof applies. Otherwise V is invertible skew-symmetric in odd characteristic, so n is even (transpose determinant gives det V=(-1)^n det V). For every i the matrix B^(i) is skew-symmetric:
    B^(i)_(a,k)=V_(a,k)/(V_(a,i)V_(k,i))
by skew-symmetry. Now n-3 is odd, so (**) gives sigma_i=0. This finishes the skew family. QED.

This is an infinite endpoint family, not a finite-field extrapolation. The coefficient criterion is invariant under row/column scalings of V: each B^(i) is only multiplied by a common nonzero scalar, after the matching normalization. Its zero/nonzero status is therefore meaningful.

More generally with the symmetric weights, if all resonant flats are circuit points and all their scalar conditions (*) hold, Theorem B applies for arbitrary n and p>=5. For example, for skew-symmetric V of even order, if p>=n-1 and all resonant flats are circuit points, there is at most one resonant multiple p at each such point (m_P=2n-4<2p). Its degree p-n+2 is odd, so (**) eliminates it. The extra flat-type assumption is essential; skew-symmetry alone has not been proved to ensure it below the endpoint.

## 6. Negative results and exact remaining gap

The new sufficient endpoint condition is not automatic. For example over F7 the following invertible inverse matrix has zero diagonal and every other entry nonzero:
    [0,6,1,6,6,5]
    [2,0,2,2,1,3]
    [6,5,0,3,3,3]
    [2,3,4,0,6,2]
    [3,4,6,2,0,2]
    [6,6,3,1,4,0]
Exact evaluation gives sigma=(6,3,5,6,4,6), all nonzero. This is NOT a counterexample to Kahn; it only disproves the idea that the scalar-zero sufficient criterion must hold for every endpoint inverse.

Another attempted route was to remove two labeled column copies and reduce two coordinate denominator weights from two to one, choosing the two index sets disjoint under the zero matching. This indeed removes all positive endpoint resonances in the logarithmic weight comparison. However, with two reduced coordinates, one lies outside the chosen affine chart. A log wedge not containing that coordinate can yield a Laurent residue detecting a coefficient with exponent zero in it. Differentiation then gives a permanent missing that row, rather than a maximal permanent. There is no justification for discarding this problem. Do not claim this two-deletion argument solves the endpoint.

The exact next targets are: (a) if all sigma_i!=0, prove that some other cohomology class with the same nonzero torus residue has zero local obstruction, or find an independent algebraic exclusion; (b) generalize the tangent primitive/gluing criterion to resonant flats with more than one containing coordinate hyperplane or positive dimension. The primitive construction treats a single homogeneous circuit point and does not establish compatibility across intersections of higher-dimensional resonant divisors. The full conjecture is not solved.

## 7. Actual finite regression

Executed /mnt/data/kahn_endpoint/check_endpoint.py with Python 3 standard library, integer modular arithmetic. Actual stdout:
    local primitive quotient 112 cases, 177876 relations PASS
    lambda transpose and homogeneity 72 PASS
    normalized skew endpoint scalar 42 PASS
    nonautomatic example n=6 p=7 [[0, 6, 1, 6, 6, 5], [2, 0, 2, 2, 1, 3], [6, 5, 0, 3, 3, 3], [2, 3, 4, 0, 6, 2], [3, 4, 6, 2, 0, 2], [6, 6, 3, 1, 4, 0]] scalars [6, 3, 5, 6, 4, 6] PASS

The local test builds the monomial transfer graph, marks relations killing a vertex, and checks that precisely one component survives with nonzero Lambda, including degrees >=p. The symmetry and endpoint checks use exact ordinary truncated polynomial expansion. These are supplemental finite checks, not machine verification of Liu's theorem, the global hypercohomology argument, or the general conjecture. The proof above is algebraic and geometric. Earlier fixed-order paper claims were not independently reaudited. No Lean execution or official upstream submission, and no historical-priority claim.
