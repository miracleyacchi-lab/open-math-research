# AOP: exact last-axis grouped Jacobian, extreme shapes, and a 3 × b × (2b−3) strip

Status: mathematical proofs below; no new Lean run, no Git write, and no assertion of novelty relative to all literature. The H3 work remains paused. We use vector dimensions, not projective dimensions, and affine cone dimension throughout. For r≥1 subtract one to obtain projective secant dimension.

## 1. Tensor and differential conventions

Let d_i≥1, eventually sort and omit all d_i=1. Put W=⊗_{i<k} C^{d_i}, M=∏_{i<k}d_i, L=∑_{i<k}(d_i−1), m=M−L, and C=C^c for the last factor. Write Y for the Segre in P(W), and X for Y×P(C) in P(W⊗C). A pure p=u_1⊗…⊗u_{k−1} with each u_i nonzero has affine tangent U(p)=∑_i u_1⊗…⊗V_i⊗…⊗u_{k−1}; changing bases to u_i as first vectors gives dim U(p)=L+1. The pure tensors span W, so their images span every quotient of W. The spanning formula and the dimension equality follow from the standard coordinate tensor basis indexed by the product of basis indices. Empty or singleton nontrivial-factor cases reduce directly to a point or a full projective space. With two nontrivial factors W is just one vector space, L=M−1, m=1, and the result specializes to the familiar determinantal formula.

The differential of the sum-of-r-pure-tensors polynomial map at (p_i⊗z_i)_i has image ∑_i (U(p_i)⊗z_i+p_i⊗C). In characteristic zero the maximum rank of this differential equals dim of the affine secant cone (generic polynomial differential rank theorem, or Terracini). Expected rank is min(Mc,r(L+c)); input columns are not independent unless one removes k−1 scaling redundancies per point. Independence here always means this expected rank, not independence of all displayed gradient columns. A rank witness plus the expected-rank upper bound suffices for nondefectivity. For r≤min(c,M) there is also the C-flattening upper bound r(M+c−r), since rank≤r matrices form a determinantal variety of that dimension. One can alternatively get the same Jacobian upper bound directly: at a generic tuple the z_i are independent, so a basis of C can send them to the first r coordinate vectors, and the elementary direct-slice bound below applies. This avoids a determinantal dimension formalization when only the generic Jacobian rank is needed.

## 2. Exact grouped-basis formula, with proved optimum in this model

Let τ(t) be the maximum dim ∑_{i=1}^t U(p_i) for t nonzero pure points of Y, with τ(0)=0. Fix t_1,...,t_c≥0 with sum r. Partition the r points into blocks I_j of size t_j, and prescribe z_i=e_j for i∈I_j, where (e_j) is a basis of C. Let S=span_i p_i. The differential image is exactly the coordinate direct sum over j of S+∑_{i∈I_j}U(p_i). Its maximum rank within this grouped-basis family is

    G(t_1,...,t_c)=∑_j min(M, r−t_j+τ(t_j)).

Proof (upper): S is spanned by the p_i, all local p_i already belong to the local tangents, and each of the other r−t_j pure points contributes at most one extra dimension. This applies to every tuple of nonzero pure points; allowing zero factor vectors is not needed. It also describes the overall maximum for this family including zero parameters, since ranks at a zero parameter specialization cannot exceed the maximum on the dense nonzero locus. For t_j=0 the slice is S, upper bound min(M,r).

Proof (attainment): for each fixed j, independently of any other j, choose its t_j local points attaining τ(t_j), pass to the quotient by their tangent span, and choose the other r−t_j points whose images span dimension min(r−t_j,M−τ(t_j)). This is possible because the images of pure tensors span the quotient. A maximal attaining minor for the j-th slice is a nonzero polynomial in the actual factor-vector coordinates, including the t_j=0 case. Take the product of one such minor for each j, and, if desired, one parameter coordinate per factor vector to avoid any zero vectors. It is a nonzero polynomial over C (indeed coefficients of each such minor are integers in coordinate bases). Hence there is a single tuple where all chosen minors are nonzero. The upper bounds and simultaneous lower bounds agree. For a Lean-ready finite existence lemma, a nonzero multivariate integer polynomial with each variable degree ≤D is nonzero at some point of {0,…,D}^N, via induction on the number of variables and the root bound. This is an existence proof, not a numerical completeness assertion.

Proof of optimum over all size partitions: define Δ(t)=τ(t)−τ(t−1) for t≥1. Choose t+1 pure points simultaneously maximizing every subset tangent-span dimension (the minors exist separately for every subset, and their product is nonzero as above). For t≥1 write U=∑_{i=1}^{t−1}U(p_i), V=U(p_t), Z=U(p_{t+1}). Dimension increments give Δ(t+1)=dim((U+V+Z)/(U+V))≤dim((U+Z)/U)=Δ(t). This includes t=1 with U=0. Thus τ is discretely concave. The upper cap min(M,·) preserves concavity (take minimum with a constant of the continuous piecewise-linear interpolation, or use adjacent increments). Hence g(t)=min(M,r−t+τ(t)) is discretely concave. Replacing two block sizes p<q−1 by p+1,q−1 cannot decrease g(p)+g(q). The sum of squares decreases, so the process terminates at balanced block sizes. Set q=floor(r/c), s=r−cq. The exact optimal basis-grouped rank is

    (c−s) min(M, r−q+τ(q)) + s min(M, r−q−1+τ(q+1)),

omitting the last term when s=0. “Basis-grouped” is essential: unconstrained generic z_i can reach greater rank.

Arithmetic certificates:
* Suppose t_max=ceil(r/c) ≤ smallest rank at which Y tangents cease to be independent (equivalently τ(t_max)=t_max(L+1)). If r+Lt_max≤M, then all grouped slices give r+Lt_j; G=r(c+L), hence nondefectivity in the subabundant regime. One needs independence only at t_max, which passes to all its subsets.
* To prove filling, it suffices that for both used block sizes t one has r−t+τ(t)≥M; if τ(t_min) is independent and r+Lt_min≥M, then this holds. Indeed while τ(t)<M, a new pure tangent can contribute at least one dimension (pure tensors span W), so τ(t)−t is nondecreasing until τ=M; after saturation r−t≥0. This also proves the sufficient condition via τ(t_min) directly.
* For the standard all-rank nondefectivity reduction, take r_−=floor(Mc/(L+c)), r_+=ceil(Mc/(L+c)). A rank witness at r_− achieving r_−(L+c) yields every lower rank by taking subsets of the direct sum of tangent spaces. A filling witness at r_+ persists for all higher ranks by adding points. If equal, one perfect witness suffices, with appropriate exception branches separated. Formula above can test both floor and ceil separately. It does not cover the mixed cross-threshold groups in general.
* If Y has three or more nontrivial factors then τ(2)=2(L+1), by choosing two coordinate pure points at Hamming distance at least 3, whose radius-one tangent supports are disjoint. Accordingly any k≥4 such shape with c<r≤2c and r+2L≤M has nondefective r-th secant without H3.

## 3. Independent last-mode points, exact defect/boundary, and citations

For 1≤r≤min(c,M), take one point per used basis direction. Formula simplifies to

    dim affine σ_r = r min(M,r+L)+(c−r)r
                    = min(r(L+c),r(M+c−r)).

The right side is also an upper bound for arbitrary configurations by parameter/flattening bound (or differential at generic last coordinates as above). Consequences:
* c≥m: all ranks classified. At r=min(c,M) the tangent rank is Mc; hence all larger r are filling. A rank is defective precisely when m<r<min(c,M); its defect is min(Mc,r(L+c))−r(M+c−r), not the unsaturated difference r(r−m) in the superabundant case. In particular the unbalanced classification of *shapes* begins at c≥m+2 if L≥2; exact safe statement is the rank interval above (e.g. for matrices L=M−1, m=1, use the interval, not k≥3 classification). Example (3,3,7), r=6: aff dim60 versus expected63, true defect3.
* c=m−1>0 and L>0: exact floor=c, ceil=c+1. At r=c, take the proven independent-last-mode configuration; each S+U(p_i) is a hyperplane in W. Since every hyperplane misses a pure point and the product of the corresponding linear evaluations on pure-factor coordinates is nonzero, choose a single pure q outside all. Add q⊗z with z≠0: the last-factor derivative supplies q⊗C, so every slice fills. Thus all ranks nondefective. Equivalently, inheritance of a filling witness from c=m via a surjective last-axis projection gives the ceil side.
* c≤m−2: all r≤c are nondefective. A useful ceiling upper bound independent of H3 is r=m: first c points get independent last vectors, append m−c pure points with arbitrary nonzero last vectors. Now S=span of all m W-pure points. For every initial point j, S+U(p_j)=W by the quotient-open argument with m−1 other points. Consequently Mc is attained. If ceil(Mc/(L+c)) equals m, this settles ceil. Writing h=m−c>0, ceil=c+h−floor(hL/(c+L)); it equals m exactly when hL<c+L. This does not settle floor when floor>c.
* a=2 in k=3: M=2b,L=b,m=b, largest c≥b, all ranks are classified by the previous formula, including unbalanced defects. a=1 reduces to matrices; it is not a k=3 AOP exception. In k=3 the equality c=m−1 is Friedland's c=(a−1)(b−1), closed without H3.

Primary prior results: Abo–Ottaviani–Peterson, [Induction for secant varieties of Segre varieties](https://arxiv.org/pdf/math/0607191), Theorem 3.4/3.5 (inductive splits), Lemma 4.1/Proposition 4.3/Theorem 4.4 (overlapping unbalanced/balanced low-rank results), §6 Questions 6.3–6.6 (classification); Catalisano–Geramita–Gimigliano, [On the ideals of Secant Varieties to certain rational varieties](https://arxiv.org/pdf/math/0609054), Theorem 2.4/Remark 2.5/Corollary 2.6 (determinantal unbalanced, c=m, and a=2); Friedland, [On the generic and typical ranks of 3-tensors](https://arxiv.org/pdf/0805.3777), §5 (5.1)–(5.11) and Conjectures 5.1/5.2. The exact affine-rank formula and direct Jacobian witnesses here rederive these overlapping regions rather than claiming to newly classify the unbalanced region. AOP Prop. 4.10 and Rem. 4.11 explicitly show (3,4,4) has projective dim σ_5 =43 instead of44 and generic rank6; therefore the blanket Conj. 5.2 as printed with only Conj. 5.1's odd-square exclusion cannot be consumed as a valid statement. Odd-square 3×(2p+1)×(2p+1) is separately exceptional at expected ceil by Strassen; citing generic rank alone is not a proof of its smaller floor or of the exact defect. Strassen primary DOI: https://doi.org/10.1016/0024-3795(83)80041-X.

## 4. Explicit integer Jacobian certificates for (3,b,2b−3), every b≥4

This is an independent all-rank strip proof in c=m−2, just inside the prior trivial boundary c=m−1. It is not a claim of novelty in the literature and does not imply all a=3. Let n=b−1≥3, c=2b−3=2n−1, M=3b, L=b+1. Fix v_l=l for l=0,…,n−1; λ=1/(8n); t_l=2v_l+λ. In A=C³ with coordinate e_1,e_2,e_3 and B=C^b with basis y_0,…,y_{n−1},y_*, take

    x_l=(1,t_l,0), z_l=(v_l,v_l²,1),
    p_l=x_l⊗y_l, q_l=z_l⊗(y_l+y_*).
    
Use all 2n=c+1 W-pure points. Give p_0 the last vector w=sum of the c last-coordinate basis vectors; give each p_j with j>0 and each q_j with j≥0 its own distinct last basis vector. Multiply each x_l by 8n to obtain integer factor vectors; this does not change tangent spans. Let S=span(p_l,q_l). Projecting away y_* gives pairs x_l,z_l linearly independent in distinct y_l columns, so dim S=2n.

Write a covector on A⊗B as tuple (H_l,H_*) of covectors on A. Put

    α_j=(-t_j,1,t_j v_j−v_j²),
    β_lj=(-t_l,1,t_l v_j−v_j²),
    R_lj=(λ−(v_l−v_j))/(λ+(v_l−v_j)), including R_jj=1.

For the p_j slice (j>0), annihilation of U(p_j) says H_j=0, H_l(x_j)=H_*(x_j)=0 for all l. Annihilation of S says H_l(x_l)=0 and H_l(z_l)+H_*(z_l)=0. In particular H_*(z_j)=0. Thus H_* is scalar multiple of α_j, and when l≠j the independent x_l,x_j span the x_3=0 plane. Hence a unique nonzero normal up to scale is H_*=α_j, H_j=0, H_l=−α_j(z_l)e_3^* for l≠j.

For the q_j slice, annihilation of U(q_j) says H_j+H_*=0, all H_l(z_j)=H_*(z_j)=0. The same pure-point equations force H_*(x_j)=0, so take H_*=α_j. For l≠j, H_l kills x_l,z_j, hence is multiple of β_lj. We have α_j(z_l)=(v_l−v_j)(v_l−v_j−λ), and β_lj(z_l)=−(v_l−v_j)(v_l−v_j+λ)≠0. Therefore H_l=−R_lj β_lj, with the diagonal formula agreeing since H_j=−α_j. This again gives a unique normal up to scale. All c base slices S+U(p_j) or S+U(q_j) are hyperplanes, so their direct sum has dimension c(M−1).

Now project the extra space U(p_0)⊗w onto the direct sum of the c one-dimensional slice quotients by evaluating these normals. All normals vanish on p_0. The quotient U(p_0)/⟨p_0⟩ has basis
   
    e_2⊗y_0, e_3⊗y_0,
    x_0⊗y_l (1≤l≤n−1),
    x_0⊗y_* .

It has L=b+1=n+2 dimensions. The p_j normals (j>0) vanish on all but e_3⊗y_0 and x_0⊗y_*. Their coefficients there are −(v_0−v_j)(v_0−v_j−λ) and 2(v_0−v_j), respectively. The two ratios for j=1 and j=2 are different and their denominators are nonzero, so these normals span exactly the two corresponding coordinate duals. Project off these two dual coordinates. The q_j normals on the other n axes have entries −R_0j on e_2⊗y_0 and 2(v_l−v_0)R_lj on x_0⊗y_l, i.e. an invertible row scaling of R.

R is invertible by an elementary norm proof: compare R to K=2I−J (all-ones J). They agree on the diagonal; off diagonal R_lj−K_lj=2λ/(λ+v_l−v_j), whose absolute value is ≤2λ/(1−λ). Thus the maximum absolute row sum of E=R−K is ≤2(n−1)λ/(1−λ)<1/4. The inverse K⁻¹=I/2+J/[2(2−n)] exists for n≥3 and has row norm ≤2. If Rz=0 then z=−K⁻¹Ez, so choosing a component of maximal absolute value gives ||z||∞≤||K⁻¹||∞||E||∞||z||∞<||z||∞ for any nonzero z. Contradiction. The same argument works for rational determinants (one may prove nonsingularity over Q via the real interpretation and extend scalars). No numerical search or unverified perturbation.

Therefore the supplemental U(p_0)⊗w maps with rank L into the quotient; the whole r=c+1 differential has dimension c(M−1)+L=(c+1)(L+c), as M=L+c+2. For b≥5 we have c>L, hence Mc/(L+c)=c+2c/(L+c) strictly between c+1 and c+2; for b=4 c=L and r=c+1 is perfect. For b≥5 append the additional pure W-point e_2⊗y_* with any nonzero last vector. Because every slice normal above has H_*=α_j and α_j(e_2)=1, the new last derivative (e_2⊗y_*)⊗C fills every hyperplane quotient, giving a full witness at r=c+2. Subset/direct-sum inheritance at floor and monotonicity at ceil prove all ranks. b=3 is excluded; n=2 makes K singular and (3,3,3) is indeed Strassen's exception, not a gap to fill with this proof.

## 5. Lean boundary and actual remaining obligations

These are mathematics with explicit verification steps, not Lean-compiled declarations. Suggested names: `pureTangent_finrank`, `pureImages_span_quotient`, `grouped_basis_jacobian_rank_exact`, `secant_maxRank_concave`, `largest_axis_secant_dim_of_le`, `c_ge_threshold_exact_allRanks`, `seam_one_below_full`, `three_near_edge_integer_witness`, `three_near_edge_nondefective_allRanks`. Over Q (or ℤ for the explicit strip), coordinate matrices + maximal nonzero minors give the proof front end; the rank-to-projective-dimension bridge is separate. Prove algebraic version only with the standard algebraic geometry differential theorem, not a claim about current Mathlib availability. The strip directly avoids reopening H3 or rerunning its accepted objects.

Remaining: a=3 rectangular interior c≤2b−4 outside finite/known exceptions; a≥4 interior c<(a−1)(b−1) requires both valid exact floor and ceil, where existing H3 only supplies accepted pieces of ceil; arbitrary k≥4 mixed abundance near critical ranks not settled by basis-grouped formula. Do not infer general AOP from the strip or the unbalanced classification. No repo write was made by this lane.
