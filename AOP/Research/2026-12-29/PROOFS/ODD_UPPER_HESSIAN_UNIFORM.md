# AOP arbitrary-order odd-upper closure via osculating-space avoidance and Grassmann dominance

Status: proposed mathematical proof of the precise sector below; secondary audit pending. Not a proof of all AOP formats. No Lean verification yet. Uses the stationarity idea in Blomenhofer–Casarotti (arXiv:2312.12335, Lemma 3.2) but proves the required stronger fixed-subspace version directly. No prior H3 claim is used.

## 1. Statement

Let X = P^1 × Y be a Segre variety over C, where Y is a product of nontrivial projective spaces with vector dimensions d_i ≥ 2. Define n_i=d_i−1, L=Σ n_i, M=∏ d_i, D=L+2. The affine ambient dimension of X is 2M, and its affine tangent dimension is D. Assume

- M = tD + q + 1, with integers t ≥ 1, q ≥ 1;
- 2q < L (thus the upper expected rank is the odd number 2t+1);
- M ≥ D^4;
- the factors of Y can be partitioned into two groups, with projective dimension sums a,b satisfying a+b=L, a,b>q, and (a−q)(b−q)>q.

Then the affine tangent span of s general actual pure points has dimension min(2M,sD) for every s≥1. In particular all secant ranks of this sector are nondefective.

One explicit sufficient condition for the last hypothesis is a≥q+1 and b≥2q+1. The stated weaker determinantal condition is useful for more balanced partitions.

## 2. A stationary-growth lemma for any fixed subspace

Let V be the ambient tensor space of Y, G the product of the general linear groups of its factors, and T_y the affine tangent space at a nonzero pure tensor y on the cone. For m≥0, let S_m be the span of m generic T_y, and for a fixed linear subspace E⊂V of dimension e let a_m be the generic value of dim(S_m∩E). Generic ranks here and below are values on nonempty Zariski open sets; pure points may be represented in projective charts. Let g be the smallest number of generic tangents spanning V. It exists since pure points span V and T_y contains y. Also g≥ceil(M/(L+1)) by dimension.

Claim: if 0<a_m=a_{m+1}, then generic S_m=V.

Proof: On the nonempty open set where the ranks and intersection dimensions have their generic values, the inclusion S_m⊂S_{m+1} gives equality of the intersections with E. The same applies to the m-tuple obtained by dropping any other point of a general (m+1)-tuple. Hence replacing one of the m points by an independent general point preserves S_m∩E. For two independent m-tuples, replace the coordinates one by one. Each consecutive pair arises from a projection of the combined 2m-tuple onto m+1 coordinates; the finitely many nonempty open conditions are simultaneous. Consequently the corresponding m-tuple intersection map to Gr(a_m,E) takes the same value for a general pair of tuples. Fixing one tuple for which this equality holds on a nonempty open fiber shows that this map is generically constant, say I⊂E with I≠0.

On the open set of all rank-maximal m-tuples, the span S_m is a morphism to a Grassmannian. Inclusion I⊂S_m is closed there and holds densely, hence on this entire open set. The intersection of S_m over all rank-maximal m-tuples is therefore nonzero and is G-invariant: G acts bijectively on this open set and sends each span to the corresponding span. The tensor representation V of G is irreducible. An elementary verification is to take a diagonal group element whose weights on the pure coordinate basis are pairwise distinct; polynomial interpolation projects any nonzero invariant subspace onto a nonzero basis vector, and permutations in the factors then give all basis vectors. Thus the common intersection must be V, proving the claim.

It follows that
`E∩S_m=0 generically whenever m≤g−e.`
Indeed, a_g=e; from the first positive a_h onward every step up to g strictly increases by at least one, since equality at a positive value would force S_m=V. Therefore e≥1+g−h, so h≥g−e+1. (E=0 is trivial.) This argument does not require E to itself be a tangent or a generic subspace.

In our setting put E2(u) equal to the linear order≤2 osculating space at any pure point u: in a normalized product chart it is spanned by u, all first derivatives, and all second derivatives in distinct factors. Its dimension e2=1+L+Σ_{i<j} n_i n_j is ≤1+L+L²/2<D². Our size hypothesis yields
`g−t ≥ M/(D−1)−(M−q−1)/D = M/[D(D−1)] + (q+1)/D > D².`
Hence t≤g−e2 and t≤g−(L+1). Applying the lemma to E=T_u and generic other tangents, then adding each successive tangent, proves that t+1 general tangents are linearly independent as subspaces. The same lemma applied to E2(u) with t−1 tangents shows that at one member u of a general t-tuple U, E2(u) meets the span of the other t−1 tangents in zero. In particular, with S_U=Σ_{x∈U}T_x, the natural map E2(u)/T_u → V/S_U is injective. To justify that both fixed-E applications hold generically in moving u as well: the ranks are open in the rank-maximal locus, and G acts transitively on pure projective points; the fixed-u open conditions give nonempty open conditions on the joint tuples.

## 3. Genuine shared-point quotient; generality in one of the two projected jets

Take U=(u_1,...,u_t), Z=(z_1,...,z_t), two actual t-tuples of pure Y points, and u=u_1. Set S_Z=Σ_{j=1}^t T_{z_j} and
`A0=S_U + span(Z),   B0=S_Z + span(U).`
By §2 the t tangents are independent. Since pure points span the ambient vector space, their generic images in any fixed quotient span independent lines until the quotient fills: select one point at a time outside the current proper inverse image and use openness. This shows that the exact generic dimensions of A0 and B0 are tD, because M=tD+q+1>tD.

In addition, for each j, one has
`A0+T_{z_j}=V,  B0+T_u=V`
on a joint nonempty generic open set of (U,Z). In the first case the t+1 general tangents at U and z_j have dimension (t+1)(L+1); adding the t−1 remaining independent generic pure points z_i reaches dimension min(M,tD+L)=M, using q+1≤L. The second equality is exactly the same argument, with Z and u providing the t+1 tangents and the other U points the remaining t−1 lines. This uses actual shared points, not independent substitutes for their projections.

Fix a general U satisfying §2, and consider the genuine span map
`φ_U: Y^t → Gr(t,V/S_U),     Z ↦ span( z_j mod S_U ).`
It is a morphism on the open set of t independent projected pure points. Write Q0=V/S_U and W0=φ_U(Z). The tangent space to the target Grassmannian is Hom(W0,Q0/W0). Using the projected points as a basis of W0, the differential's contribution when varying z_j is the component in Hom(span( z_j mod S_U ),Q0/W0); its possible values are precisely the image of T_{z_j} modulo A0. (The pure line itself is already killed in this quotient.) The equality A0+T_{z_j}=V gives surjectivity onto this entire component. The parameters z_j vary independently, so the total differential is surjective. In characteristic zero this implies the span map is dominant. All these rank equalities hold for generic fixed U and generic Z: a nonempty open in a product of irreducible varieties has nonempty open fibers over a dense open set after discarding any exceptional parameter choices, as one sees in affine charts from a nonzero polynomial defining a basic open.

Dualizing, A0^⊥ is a general (q+1)-dimensional subspace of (V/S_U)^*. The restriction to the injected E2(u)/T_u from §2 is a surjective linear map (V/S_U)^* → (E2(u)/T_u)^*. The induced rational map on (q+1)-plane Grassmannians is dominant: every (q+1)-plane in the latter space can be lifted by a linear section of the restriction map. Thus the second-order jet of A0^⊥ at u is a general (q+1)-plane of quadratic forms on the free local tangent coordinates, consisting only of mixed terms between distinct factors. More explicitly, fix a product chart at u with coordinates x_i in C^{n_i}, and use the fact that E2(u)/T_u is spanned independently by exactly the coordinate derivatives x_{iα} x_{jβ} for i≠j. No generality of the simultaneous pair of annihilator spaces is asserted or needed.

At the same u, all B0^⊥ forms vanish simply (possibly to higher order individually). Their joint first-order map
`B: C^L → (B0^⊥)^* ≅ C^{q+1}`
is surjective because B0+T_u=V. This holds on a nonempty open set in the same Z parameters. It is simultaneous with any generic open condition obtained on the A0 second-order jet, by irreducibility. In particular it does not require that B be independent of that jet.

## 4. Uniform full-rank quadratic pencil

Let H be the vector space of symmetric matrices of quadratic forms with zero diagonal blocks in the tangent decomposition C^{n_1}⊕...⊕C^{n_k}. Scalar normalization of the mixed entries is immaterial over C. The partition from §1 provides a subspace of such matrices
`[[0,C],[C^T,0]], C∈Mat_{a×b}(C).`
Rank is exactly twice rank(C). There exists a (q+1)-dimensional subspace of these cross-block matrices in which every nonzero matrix has rank at least 2q+2. Indeed, the closed set rank(C)≤q in Mat_{a×b} has codimension (a−q)(b−q): on each chart with a nonzero q×q minor a rank-q matrix is determined by q(a+b−q) entries, and smaller-rank matrix loci have no larger dimension. Choose q+1 variable matrices C_0,...,C_q. For each [λ]∈P^q the linear map from this parameter space to Mat_{a×b} given by Σ λ_i C_i is surjective. The incidence of a rank≤q combination has dimension at most dim(parameter space)−(a−q)(b−q)+q, strictly below the entire parameter space. Therefore a generic tuple has no rank≤q nonzero combination; in particular its matrices are linearly independent. This gives the claimed subspace. Equivalently, for a≥q+1 and b≥2q+1 one can construct it explicitly via the multiplication maps from polynomials of degree≤q to those of degree≤2q by every nonzero polynomial of degree≤q.

The minimum-rank property of a (q+1)-plane in H is open: its failure is the image of the closed incidence of a projective point on that plane of low rank, a closed image by projectivity of the fibers. The explicit existence just proved makes the open nonempty. By §3, for general genuine U,Z we may therefore choose an annihilator basis at A0 whose Hessian matrices H_i have the property
`rank(H_λ)≥2q+2 for every nonzero H_λ=Σ λ_i H_i.`
At the same U,Z the linear map B from §3 is surjective.

## 5. Coupling despite dependence of the two jets

Let Q(v)=(v^T H_i v/2)_{i=0}^q and let B(v) be the surjective linear first-jet map. Write K=ker B, of dimension L−q−1. We prove that the projectivized map
`v ↦ ([Q(v)],[B(v)])`
has differential rank 2q at a general v. Work on the nonempty set where both values are nonzero. The differential to the second projective component is surjective onto its q-dimensional tangent space; in particular it vanishes on K. It suffices that the first component's differential restricted to K is onto C^{q+1}/span Q(v). If it were not, a nonzero covector λ on C^{q+1} would annihilate all dQ_v(K) and Q(v). In particular H_λ v ∈ K^⊥ (the dual annihilator of K), since dQ_i(v)(w)=w^T H_i v.

For a fixed projective λ, the linear space of v satisfying this necessary bad condition has dimension at most
`dim ker H_λ + dim K^⊥ ≤ L−(2q+2)+(q+1)=L−q−1.`
Letting [λ] range over P^q gives an incidence of dimension at most L−1. Hence a general v does not satisfy any such bad condition, irrespective of the relationship between the Hessian pencil and B. Choosing v also with Q(v) and B(v) both nonzero is possible: Q contains independent nonzero quadrics and B is surjective. At such v the first differential on K has rank q, and the second differential rank q gives total rank 2q. This is the required coupled result, not merely a statement about the two separate derivatives.

## 6. Actual odd tangent construction and all-rank conclusion

Consider 2t actual points on X: (e0,u_i) and (e1,z_j), where e0,e1 are a vector basis of the first factor. Their affine tangent span is A0 ⊕ B0. Thus at s=2t, the expected dimension 2tD is attained. Add one genuine pure point (e0+e1,p), with p in Y. The resulting tangent span has rank
`dim(A0+Cp)+dim(B0+Cp)+rank(T_p/Cp → V/(A0+Cp) ⊕ V/(B0+Cp)).`
This follows by differentiating the first factor (giving independent copies of p in the two slices) and the Y factors (giving the common diagonal derivative). For a p where neither projected value is zero, each of the first two dimensions is M−q, and the final map is the differential at p of the pair of projectivized annihilator evaluations.

At u all A0 annihilators vanish to order ≥2 and all B0 annihilators to order ≥1. For the actual pure path p(ε,v) formed from factor coordinates u+ε v, their coefficient vectors expand as ε² Q(v)+O(ε³) and ε B(v)+O(ε²). For a v satisfying §5, the normalized projective maps by dividing these powers of ε are regular at ε=0, where their direction derivative is exactly the rank-2q derivative of §5. To avoid redundant radial coordinates, use any chart v_k=1 with v_k≠0 (the homogeneous maps lose the radial direction, so restricting to this chart does not lower their derivative rank). The corresponding derivative minor as a regular rational function of ε and these direction coordinates remains nonzero for some ε≠0; no artificial jet points are substituted for actual pure points. Thus rank 2q holds for the genuine common-site differential at an actual p=p(ε,v). The rank formula gives 2(M−q)+2q=2M, so s=2t+1 fills.

Since 2q<L, one has 2tD<2M<(2t+1)D; hence 2t and 2t+1 are exactly the lower and upper expected ranks. Removing tangent spaces from the independent 2t-tuple preserves their independence; adjoining further points to a spanning tuple preserves spanning. The two witnesses therefore give every s and finish §1.

## 7. An infinite mixed-format example including an exact split obstruction

For an odd prime m≥7, take Y with A=2^m−6m+2 vector dimensions 2 and B=2m−1 vector dimensions 4, then X adds one vector dimension 2. Here
`L=A+3B=2^m−1, D=2^m+1, M=2^(A+2B)=2^(2^m−2m).`
Fermat gives 2^m≡2 mod 2m (mod m by primality and mod 2 by parity). Also 2^m≡−1 mod D. Thus 2^(2^m−2m)≡2²=4 mod D, so q=3 and t=(M−4)/D. Since 2^m−2m≥4(m+1) for m≥7, M≥D^4. There are at least four binary factors; partition four into the group a=4 and all the others into b=L−4. Then (a−3)(b−3)=L−7>3, and 2q<L. The theorem applies to all ranks of these mixed, large-order formats.

The upper critical rank s=2t+1 also gives an exact obstruction to any pure same-sign first AOP split in these shapes. Since M is divisible by 4 and D≡1 mod 4, t=(M−4)/D≡0 mod 4, hence s≡1 mod 4. The integer room at s is R=2M−sD=6−L; put r=−R=L−6. For each axis its vector dimension d is 2 or 4 and L_j=D−d; thus 0<r<L_j and s≡1 mod d. A proper pure split of that axis with left dimension 0<x<d and left mark count k would have left room R' satisfying
`d R'=xR+L_j(xs−dk).`
If both child rooms are nonpositive, then R≤R'≤0, so
`−(d−x)r/L_j ≤ xs−dk ≤ xr/L_j.`
The entire interval lies strictly inside (−(d−x),x), but the integer xs−dk is congruent to x modulo d, so no such integer can belong to that interval. This excludes all first binary splits, and all same-sign multiway splits as well because grouping any one block vs the rest would yield an eligible binary split. No claim of priority or of nondefectivity being previously unknown is made. This just demonstrates a genuinely geometric all-rank proof for a mixed-dimensional infinite family in which pure same-sign splitting cannot even start at the upper critical rank.

## 8. Boundary and open cases

The proof does not extend to 2q≥L with the current minimum-rank argument: direction-only projected derivatives lose the radial variable, and perfect/lower-critical cases generally require the genuine cubic/quadratic radial column. The partition determinantal inequality is a sufficient condition, not necessary. For formats failing it or M≥D^4, the theorem gives no conclusion. No numerical evidence is treated as universal rank. Previous exact room-one cubic certificates are separate finite witnesses. AOP as a whole remains open in this work.
