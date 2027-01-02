# One actual binary axis adjoining the elementary unbalanced boundary: controlled hyperplane tangent transfer

Paper-level exact all-rank result, new actual single-axis transfer mechanism using genuinely constrained pure hyperplane sections and one ordinary owner motion. No numerical rank, no Lean, no reliance on conjectural H3/AOP or arbitrary Hom. Independent audit required; any literature overlap is an alternate proof, not claimed novelty for previously covered individual formats.

## 1. Theorem and precise critical ranks

Let integers A,B≥3, N=AB, L=A+B−2, C=N−L, and assume N≥2L+3 (equivalently C−3≥L). Then the actual Segre product of vector dimensions (2,A,B,C) has expected ordinary affine secant dimension at every rank:

   dim aff σ_r = min(r(N+1), 2NC).

Write W=C^A⊗C^B, dim W=N, Z=C^C, dim Z=C. The actual core Segre (A,B,C) has affine tangent width G=C+L=N. The full format width is F=N+1. Since 2C>N+1 and C<N+1,

   2NC/(N+1)=2C−2C/(N+1) lies strictly between 2C−2 and 2C−1.

Thus true floor p_−=2C−2, ceil p_+=2C−1. We prove ordinary independence at p_− and full ambient at p_+; deletion/append gives all ranks.

The elementary core lower holds at every t≤C=N−L: pick t pure independent W-products and t independent vectors of Z. Its tangent span is S⊗Z plus, in each selected independent slice, the matrix Segre tangent projected modulo S. Each projected tangent has exactly L dimensions: for each own q, the other t−1 generic pure W-products are independent modulo its (L+1)-dimensional matrix tangent, because t−1≤N−L−1 and pure products span W. These are simultaneous finite nonempty rank opens on actual labels. Thus rank t(C+L)=tN. In a binary split at p_−, put C−1 ordinary core labels in each actual binary state; in each word the other state's labels supply C−1 actual pure scalar columns. By this ordinary lower and the generic pure increment fact these are independent as long as within ambient, since other labels independently generic. Total raw per slice (N+1)(C−1)=NC−L−1<P_core. Common label opens suffice. This proves p_−.

## 2. Source generic pure matrix labels and actual constrained hyperplanes

At p_+ place t_D=C actual ordinary labels in binary source state D and t_R=C−1 labels in target state R. We will explicitly construct all core labels.

Choose source W-pure labels q_1,...,q_C generically. Put S_D=span(q_i), dim C. Write T_i the actual affine tangent of the matrix Segre at q_i (dim L+1). Require T_i∩S_D=C q_i for all i, nonempty simultaneous rank-open by the elementary argument above. Fix a linear complement J_i≤T_i to C q_i, dim L, so W=S_D⊕J_i and the quotient map π_D:W→W/S_D restricts isomorphically on J_i. In notation below J_i π_D(w) denotes this unique inverse-lift in J_i. Each w has a unique expression

   w = Σ_{l=1}^C a_{li}(w) q_l + J_i π_D(w),

where a_{li} are actual linear coefficient functionals for this decomposition.

For each selected index j=1,...,L (all j<C), define actual hyperplane

   H_j = ker a_{Cj} = span(q_l: l≠C)+T_j.

Indeed it has dimension N−1, since T_j∩S_D=C q_j and j≠C. It excludes q_C and contains T_j. We also require its defining bilinear form on A×B to have rank≥2. This holds generically and the following explicit nonempty-open witness suffices for each j separately:

Fix q_j=e_1⊗f_1. Project W by T_j to U'=(C^A/C e_1)⊗(C^B/C f_1), dim (A−1)(B−1)=C−1. Choose a rank-2 bilinear form on U' (both factors have dim≥2). The pure products annihilated by any nonzero bilinear form span its hyperplane: after bringing a rank-r form to diagonal pairings in coordinates, its kernel is spanned by all non-paired elementary products and by differences e_i⊗f_i−e_j⊗f_j among paired places; the latter are realized by the zero-form pure vector (e_i+e_j)⊗(f_i−f_j) minus off-diagonal products. This works for rank one as well. Choose C−2 independent actual pure products spanning the rank-2 hyperplane, lift into W as source q_l for l≠j,C, choose q_C pure with nonzero form. Then span(q_l:l≠C)+T_j is preimage of that hyperplane and its defining form rank2. This individual witness shows the rank≥2 condition is a nonempty algebraic open on the locus of the true codimension-one source sum. Intersect it for finitely many j with the true generic source rank conditions on the irreducible product of source pure parameter spaces; all still hold simultaneously. Fix such one source tuple.

For the selected j≤L require target pure label w_j∈H_j. For j>L up to C−1 allow arbitrary pure w_j∈W. The selected pure loci are irreducible: the bilinear polynomial defining H_j has rank≥2 and is irreducible (any factorization of a bihomogeneous degree-(1,1) form would be a product of factor-axis linear forms, hence rank1). The locus of its nonzero factor tuples remains irreducible and parametrizes these actual nonzero pure marks; or work on its projective pure locus. Each selected pure locus spans its H_j by the preceding elementary pure-zero span proof. Thus the joint target parameter product (selected constrained labels, others free) is irreducible; no independent/artificial relative linear data is introduced.

## 3. All actual common target rank opens

Put S_R=span(w_1,...,w_{C−1}). We impose the following simultaneous nonempty open conditions on that true constrained target product:

 (i) T_C+S_R=W, a direct sum because dims L+1 and C−1 total N. For each constrained pure locus H_j, H_j+T_C=W because it excludes q_C∈T_C. Its pure projections therefore span W/T_C. Select the L constrained labels independently modulo T_C, then remaining free pure labels to complete a basis of that quotient, dim C−1. Feasible C−1>L by the guard. This proves (i), in particular S_R dim C−1 and J_C projects isomorphically to W/(S_R+C q_C), dim L.

 (ii) The selected vectors π_D(w_j), j=1,...,L, form a basis of W/S_D. Indeed H_j+S_D=W since q_C∈S_D is excluded by H_j. The projected actual pure labels from each H_j span the quotient, so select them successively independent. This is a nonempty rank open.

 (iii) For every index j=1,...,C−1,

    T_{w_j}^{mat} + S_R + C q_j = W,

with the expected direct quotient dimensions: dim(T_{w_j}^{mat}+S_R)=N−1, q_j outside it. To prove the nonempty open for each j, fix first w_j in its permitted pure locus such that q_j∉T_{w_j}^{mat}. This is possible even if constrained: H_j includes T_{q_j} and its defining bilinear form annihilates both q_j factor lines; choose first factor not proportional to that of q_j, and a second factor in the resulting linear-form kernel not proportional to its second factor (kernel dim≥B−1≥2, contains the q_j second line). Thus w_j shares neither factor with q_j. A pure q is in the matrix tangent at w exactly when it shares at least one factor (project to the quotient tensor of the two factor complements), giving the condition. For an unconstrained j choose likewise generically.

    Now quotient by T_{w_j}^{mat}+C q_j, dimension L+2. Remaining quotient dimension C−2. Any other constrained H_k projects to a subspace of dimension at least C−3, since H_k has codimension one in W; its permitted pure labels span that image. There are at most L such remaining constrained labels, and C−3≥L. Select them independently in this quotient one at a time. Then select the other free pure labels to complete a basis; there are exactly C−2 total remaining target labels. Since w_j already belongs to its own tangent, this proves the stated rank and q_j condition. Each j is a separate nonempty open on the SAME full target parameter product.

All finite opens (i)–(iii) therefore intersect by irreducibility. Fix a tuple satisfying them. In particular, for j<C let φ_j be any nonzero functional on W annihilating T_{w_j}^{mat}+S_R, unique up to scalar, with φ_j(q_j)≠0. No use of independent hypothetical conormals.

## 4. Actual last-axis basis and true local kernel/coker

Choose actual coordinate basis e_1,...,e_C for Z. Fix ε≠0. Source last vectors

   v_j=e_j+ε e_C for 1≤j≤L,
   v_j=e_j for L<j≤C.

These form a real basis (over C) of Z. Their actual core pure labels are q_j⊗v_j at the source binary coordinate. Target last vectors are z_j=e_j for j=1,...,C−1, with actual core labels w_j⊗e_j at the target binary coordinate.

At source, the C own ordinary core tangent frames are independent and together surject W⊗Z: they contain S_D⊗Z and projected direct sum of every J_i⊗v_i, filling (W/S_D)⊗Z. The raw size C·G=NC equals ambient. More explicitly their frame comprises per owner q_l⊗Z (all last-axis variations), plus J_l⊗v_l (the L remaining matrix tangent columns). This is a valid actual tangent basis per owner, with no duplicated radial direction, and their full sum is a direct decomposition because the v_i are basis and J_i project isomorphically. Incoming target pure scalar marks w_j⊗e_j, j<C, give kernel dimension C−1: a basis relation for each j is its scalar coefficient one minus its unique representation in these source own tangent frames. These are true raw binary-split tangent matrix relations, not abstract marked rows.

At target, the own ordinary target core span is S_R⊗Z plus T_{w_j}^{mat}⊗e_j for j<C. Its quotient has one line (with functional φ_j) at each occupied j<C and W/S_R at the missing slice e_C. This follows exactly from §3 (iii). Incoming source scalar q_j⊗v_j for j<C has nonzero occupied j-component φ_j(q_j), and no other occupied component (only optional e_C term). These C−1 probes pivot all occupied residual lines independently, with their true e_C tails eliminated along that pivot. The final source probe q_C⊗v_C=q_C⊗e_C is nonzero in remaining W/S_R by §3 (i). Hence the genuine target local cokernel is identified with

   (W/(S_R+C q_C)) ⊗ e_C,

dim L, by eliminating the occupied pivots. In particular a vector originally supported only at e_C has exactly its ordinary class modulo S_R+C q_C; no projection alteration. All target own plus incoming raw columns are independent (or directly rank compute using the pivot description).

## 5. One actual owner motion and exact full upper rank

Keep every label fixed except actual source owner C, moving its binary-axis vector from e_D toward e_R, with a literal affine chart parameter τ. The original source owner C core tangent columns differentiate to the SAME core tangent columns in target slice; its binary-axis direction scalar column is constant (the added-axis replacement vector stays e_R). Other owners' columns unchanged. Thus in the true original raw source kernel, derivative projection to target cokernel extracts precisely the source owner C part of the unique source tangent representation, up to a harmless minus sign.

For a selected j≤L, its incoming target mark is

   w_j⊗e_j = w_j⊗v_j−ε w_j⊗v_C.

Use the decompositions §2 in each respective source basis slice. The owner C contribution of the first slice v_j is a_{Cj}(w_j) q_C⊗v_j=0, by w_j∈H_j (its J_j part belongs only owner j≠C). The owner C contribution of the second slice is exactly

   −ε ( a_{CC}(w_j) q_C + J_C π_D(w_j) ) ⊗ v_C.

There is no other owner-C contribution. Project to the true target cokernel of §4: q_C term vanishes there, v_C=e_C. Therefore the derivative images of these L actual source kernel relations are the nonzero multiple ε of

   [J_C π_D(w_j)] ⊗ e_C,  j=1,...,L,

up to common sign. They form a basis of the true target cokernel by (i) and (ii). Source original slice was already full, target was the only original cokernel; hence the projected derivative of the real binary owner motion surjects on the entire cokernel. The elementary Schur pivot lemma now gives full rank for the original ordinary tangent matrix at a suitable finite nonzero τ: eliminate the original full-rank pivots, the leading residual first derivative minor is nonzero. Openness proves generic full ambient at p_+=2C−1. This is one actual pure-owner movement only, no independent Hom matrix substitution.

Together with p_−, every ordinary rank follows. The precise pure label data, dimension/independence conditions and a constructive algebraic rank-open witness for each constrained section are above. Neither a claimed arbitrary mixed generic theorem nor a formal project/paper conclusion outside this endpoint is used.

## 6. Scope

The boundary C=AB−A−B+2 is exactly the elementary rectangular matrix-core unbalanced threshold. The outer four-factor format need not itself be unbalanced. This is an actual proof for that exact infinite family, including arbitrary min A≥3 (under N≥2L+3) and unbounded B/A. It does not prove neighboring C or arbitrary binary adjoining. In particular when C=N−L+u,u>0, source tangent alone is no longer full and additional missing-last-slice filler/transfer is needed; not silently imported here.
