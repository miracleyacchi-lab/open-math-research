# One binary adjoining: actual multiple missing slices via constrained fillers, primary anchor and radial relay

Paper-level theorem extends source 7f27f938a262acfd096997e3a12ddfbc3226aeec225e5524d6f3b8857842ab30 from the exact unbalanced boundary to the entire natural one-axis interval where the elementary core lower can supply both adjacent ranks. New true geometry fills all source missing slices, obtains primary L directions and one independent radial relay direction in each target missing slice, and treats both lower and upper mixed side without assuming generic arbitrary relative Hom. No Lean or numerical ranks, independent audit required.

## 1. Exact theorem and arithmetic

Let actual integer A,B≥3, N=AB, L=A+B−2, and H=N−L. Assume N≥2L+3 (so H−3≥L). Choose ANY integer u with

    0≤u≤floor(H/L),  and C=H+u.

Then the actual four-factor Segre of vector widths (2,A,B,C) has expected ordinary affine secant dimension min(rF,2NC) at every rank r, where core affine width G=C+L=N+u and full width F=N+u+1. Thus the entire free near-unbalanced interval C=N−L through N−L+floor((N−L)/L), arbitrary A,B under the guard, is proven without a divisibility restriction.

Put z=NC/F. Then H−z=(H−Lu)/F∈[0,1), by the displayed u guard. Consequently both adjacent r lie among p0=2H−2, p1=2H−1, p2=2H. If Lu=H then critical p2 itself perfect; otherwise 2H−2<2z<2H, with crossover at p1.

The elementary actual core independence for every t≤min(C,H) holds as in original boundary §1: use t independent last-axis vectors, generic independent first-two pure labels, and each own matrix tangent projected modulo generic radial span with L independent directions (generic pure increments modulo fixed tangent). Thus uniform binary split p0 with H−1 owners each gives independent ordinary tangent columns in both slices, including the other H−1 pure scalar labels; raw per slice F(H−1)<NC (difference=(L+1)(u+1)). Uniform binary split p2 with H owners each gives full rank per slice by the same actual lower+pure increments because F H≥NC (difference H−Lu≥0). These are simultaneous generic rank opens on common actual labels. Accordingly only the mixed p1 needs work, and if Lu=H we are already done. Henceforth Lu≤H−1.

At p1 place H original ordinary owners in source binary state D, H−1 in target binary state R. We will construct an actual source full block, target independent block. Their resulting kernel and coker dimensions must be

    K=H−1−Lu≥0,
    Q=(L+1)(u+1)−1=L(u+1)+u.

We build a genuine projected motion of rank min(K,Q), including perfect equality, no extrapolation from one side.

## 2. Exact source pure labels and DISTINCT constrained hyperplanes

Write W=C^A⊗C^B dim N. Choose generic source pure labels q_1,...,q_H with S_D=span(q_i) dim H and true matrix affine tangents T_i (dim L+1) satisfying T_i∩S_D=C q_i. Fix actual linear complements J_i in T_i of q_i, dim L; W=S_D⊕J_i, π_D:W→U=W/S_D restricts isomorphically on J_i. For w∈W use exact representation

    w=Σ_{l=1}^H a_{li}(w)q_l + J_i π_D(w),

where J_i π_D denotes inverse-lift via that complement. For any distinct source indices a,j define

    H_{a,j}=ker a_{aj}=span(q_l:l≠a)+T_j,

a true hyperplane excluding q_a, containing T_j, and intersecting S_D in span(q_l:l≠a).

All H_{a,j} we will use can be chosen simultaneously with defining bilinear form of rank≥2, and pairwise DISTINCT. Here is the actual generic proof.

For fixed a≠j, set q_j=e_1⊗f_1 and project modulo T_j to reduced matrix space U'=(C^{A−1})⊗(C^{B−1}) dim H−1. Choose a rank-2 bilinear normal F' there. Its zero-form pure products span its hyperplane: in coordinates diagonalizing the paired indices, all off-pair elementary products and paired diagonal differences are spanned by pure zeros (diagonal difference obtained from (e_i+e_k)⊗(f_i−f_k) and off-diagonals). Select H−2 independent such pure products, lifting to the labels q_l, l≠a,j; select q_a pure outside the normal. This gives an actual rank2 H_{a,j}. To ensure H_{a,j} differs from H_{a,k} for any specified k≠a,j as well, choose that q_k in the reduced pure zero locus at a point with nonzero derivative of F', e.g. offdiagonal rank2 pair e'_1⊗f'_2, derivative varying second factor toward f'_1. Extend this nonzero pure label to the H−2-label basis of the zero hyperplane by the pure-zero spanning fact. Thus H_{a,j} does NOT contain T_k in this witness, whereas H_{a,k} does. The rank2 and distinct-normal tests are nonempty algebraic opens for each specified pair/triple on the codimension-one true hyperplane locus. Intersect all finitely many with actual generic source rank opens on the irreducible pure-source product. For differing anchor indices a≠b, H_{a,j} and H_{b,k} already differ by their distinct restrictions to S_D. For the same anchor distinct j, the witness just given proves their generic distinction. Fix one genuine common source tuple.

Each constrained target pure locus in H_{a,j} is irreducible (nonzero bilinear rank≥2 polynomial is irreducible, any product factorization in bidegree(1,1) gives rank1). Its nonzero pure factor tuples parametrize actual nonzero W-pures, and their span is precisely H_{a,j} by the above elementary fact. The eventual target parameter space (one such locus per constrained target label, free pure locus otherwise) is therefore irreducible. We will use rank-open intersections, not independent artificial normals.

### A useful projected pure selection fact, including when every label is constrained

Fix any quotient E of W of dimension r≥2. Given r desired distinct actual pure labels, each either free, or restricted to a separate DISTINCT H_{a,j} of rank≥2, their projected allowable pure loci span subspaces of E of dimension≥r−1 (full for free labels). If a hyperplane's projected span is proper then the quotient kernel is contained in that hyperplane, so distinct such proper projected hyperplanes remain distinct. Hence actual projected allowable labels can be selected independent: if some projected span is full, choose that last, and choose the first r−1 successively since every span dimension≥r−1. Otherwise all projected spans are distinct proper hyperplanes; take last one, choose one earlier pure projected vector outside it, extend by r−2 labels successively (dimension≥r−1), then last can be chosen outside their span because that span has a vector outside the last hyperplane. The argument uses genuine pure sets spanning each image, not arbitrary selected vectors. This exact elementary selection fact removes the potential perfect-case issue when no target label is free.

## 3. Allocate actual primary and relay kernel labels

Let R0=min(K,Q). Choose nonnegative integers p_h≤L for h=0,...,u and k_h∈{0,1} for h=1,...,u with Σ_{h=0}^u p_h+Σ_{h=1}^u k_h=R0. This is possible because total capacity is (u+1)L+u=Q. If K≤Q this uses all K available kernel slots. If K≥Q use all capacities p_h=L,k_h=1.

Among the H−1 target-label indices j define disjoint sets:

* for each h=1,...,u, L filler indices F_h; choose an anchor a_h∈F_h;
* for each h with k_h=1, one extra relay index r_h, separate from all fillers;
* for h=0,...,u, p_h primary indices P_h, distinct from all fillers/relay;
* every remaining index unassigned.

There are Lu+R0≤Lu+K=H−1 used indices, so no overload. Put a_0=H, a source-only index. If u=0 use no fillers/relay. Assign target actual pure W-labels w_j as follows, one permitted hyperplane constraint per used label and none for unassigned:

* every filler label and every extra relay label w_j lies in H_{H,j};
* every primary label j∈P_h lies in H_{a_h,j}.

All chosen a≠j (primary sets disjoint from fillers, H source-only), and all constraint hyperplanes are distinct by §2.

## 4. Exact simultaneous target opens, including radial relay coefficient

Put S_R=span(w_1,...,w_{H−1}). Impose the following finite nonempty opens on the SAME actual constrained target product.

(a) For each anchor a=H or any a_h, T_a+S_R=W with direct sum. In quotient W/T_a of dim H−1, choose all H−1 permitted target labels independently by §2 projected pure selection lemma. In particular S_R dim H−1, J_a projects isomorphically to W/(S_R+C q_a) of dim L for every anchor.

(b) For each occupied index j=1,...,H−1, require T_{w_j}^{mat}+S_R dim N−1 and q_j outside. In addition for every anchor a_h require q_H also outside T_{w_{a_h}}^{mat}+S_R. Prove each test separately for fixed j and fixed q among these required labels (q=q_j or q_H). First choose w_j in its allowed pure locus with q∉T_{w_j}^{mat}; a pure q lies in that tangent only if it shares one of its two factor lines. For a constrained bilinear locus one can choose a first factor not that of q, then a second factor in its bilinear-form kernel not the second line of q (kernel dimension≥B−1≥2); if the first-factor evaluation is zero, choose freely. Thus no shared factors; free locus likewise. Now quotient W/(T_{w_j}^{mat}+C q) has dim H−2. The remaining H−2 target labels can be independently selected in that quotient by §2 selection lemma (all remaining constraint hyperplanes distinct). This proves the exact rank and q condition since w_j belongs to its own tangent. Finite intersection over j and q gives all tests. Write φ_j a nonzero linear functional annihilating T_{w_j}^{mat}+S_R, a one-dimensional conormal line, normalized arbitrarily; φ_j(q_j)≠0 for all j, φ_{a_h}(q_H)≠0.

(c) For every primary group P_h its actual projected labels π_D(w_j), j∈P_h, are independent. Each H_{a_h,j} excludes q_{a_h}∈S_D, giving full projected pure span U, so choose p_h≤L successively independent. This proves each group open.

(d) Each filler group F_h has independent π_D(w_j) spanning U. Same full-span argument, H_{H,j} excludes q_H. When an extra relay label r_h is present, require the **augmented** L+1 vectors

   (π_D(w_j), a_{HH}(w_j)),   j∈F_h∪{r_h},

to be independent in U⊕C. Here a_{HH} is the actual radial q_H coefficient in the decomposition by J_H of §2. This is a nonempty rank-open as follows. On H_{H,j}, the normalized functional a_{Hj} restricts to the same coefficient on S_D as a_{HH}. Thus for w∈H_{H,j},

   a_{HH}(w)=ℓ_j(π_D(w)),   ℓ_j(u')=−a_{Hj}(J_H u').

The ℓ_j for differing j in this group are distinct, since their hyperplane defining normalized forms a_{Hj} restrict identically to S_D and different H_{H,j} imply different restrictions to J_H. Each constrained pure locus projects with full span U. Choose first filler projected vector outside the kernel of ℓ_i−ℓ_{r_h} (some filler i, distinct functionals), then choose other L−1 filler projections successively independent in U. The linear functional ℓ_* interpolating their L augmented values differs from ℓ_{r_h}. Choose the extra relay projected pure vector outside ker(ℓ_*−ℓ_{r_h}). This proves the augmented independence. Equivalently unique coefficients β_j for j∈F_h satisfy

    π_D(w_{r_h})=Σ β_j π_D(w_j),

and their actual residual

    R_h=w_{r_h}−Σ β_j w_j∈S_D

has **nonzero actual coefficient a_{HH}(R_h) of q_H**.

All tests (a)–(d) are nonempty opens on the same irreducible constrained target product. Thus choose one actual tuple satisfying every test simultaneously. The projected selection lemma was used also when every target label is constrained (e.g. perfect crossover), so no unproven generic padding claim at that boundary.

## 5. Actual last-axis choices and exact source/target ranks

Take actual Z=C^C with basis e_1,...,e_H,f_1,...,f_u. Set Z_D=span(e_i). Choose any ε≠0. Actual source last vectors

    v_j=e_j+ε e_{a_h} if j∈P_h, otherwise v_j=e_j,

for 1≤j≤H (a_0=H). All anchors disjoint from primary labels, so v_i are a basis of Z_D. Actual source pure core labels q_i⊗v_i in binary state D. Target last vectors for j=1,...,H−1:

    z_j=e_j+f_h if j∈F_h or j=r_h, otherwise z_j=e_j.

These are independent; target missing complement Z_new=span(e_H,f_1,...,f_u) is direct to span(z_j). Actual target pure core labels w_j⊗z_j in binary state R.

Source own tangent frame per owner i consists of q_i⊗Z plus J_i⊗v_i. This is a legitimate actual full affine tangent basis (radial included only once). Sum of the own frames direct and dimension HG: S_D⊗Z plus independent projected U⊗Z_D. Own quotient exactly U⊗span(f_h), dim Lu. Incoming target scalar marks w_j⊗z_j for filler j∈F_h project onto independent basis π_D(w_j)⊗f_h of this quotient. Thus source genuine block full, kernel dimension K=H−1−Lu. Explicit independent kernel relations modulo source own tangent:

* Every primary or unassigned target j has z_j=e_j∈Z_D, so its pure mark is in source own span and has unique representation in source own frames. Kernel relation from this incoming scalar coefficient one minus that representation.
* For every r_h, take the incoming scalar combination w_{r_h}⊗z_{r_h}−Σ_{j∈F_h} β_j w_j⊗z_j. Its missing-slice part is R_h⊗f_h with R_h∈S_D, and occupied parts in W⊗Z_D, so in source own span, unique representation. Its coefficient at incoming r_h is one; only besides that uses filler labels.

These form a kernel basis since they have unique distinct non-filler incoming coordinates and there are K of them. The filler coefficients are actual independent source-quotient pivots. No fake kernel inputs.

Target own tangent span contains S_R⊗Z and T_{w_j}^{mat}⊗z_j per occupied j. Quotient has one line with φ_j at each z_j, and arbitrary W/S_R at each missing direction Z_new, by §4 (b). Incoming source pure scalars q_i⊗v_i for i<H pivot all occupied lines: each column has own pivot φ_i(q_i)≠0, and only possible other occupied term in a primary column at its anchor a_h (not primary). Indeed e_a=z_a−f_h for filler anchor a_h, e_H purely missing; other nonprimary v_i=e_i either z_i or z_i−f_h. Thus pivot matrix triangular after eliminating primary rows first, then nonprimary rows, and invertible. Final source scalar q_H⊗v_H=q_H⊗e_H nonzero mod S_R by §4 (a). Actual target block therefore has independent raw columns, and its true cokernel is identified by these real pivots with

   ((W/S_R)⊗Z_new)/(C[q_H]⊗e_H).

Its direct summands: e_H slice dim L and each f_h slice dim L+1, Q=(L+1)(u+1)−1. A vector already supported on missing directions is just its indicated quotient class; occupied pivots eliminate it only via the one q_H at e_H. No independent fake row projection.

## 6. Actual binary motion, primary transfers, and confinement to true summands

Move only actual source anchor owners a=H,a_h in the physical binary-axis coordinate from D toward R, with rates λ_a (arbitrary complex scalars); keep every core vector fixed. The owner's own core affine tangent columns differentiate to the SAME core columns in R with λ_a; its binary direction scalar column is constant in the affine chart. These are true original raw tangent motions. All source kernel relations are represented in true own affine frames as above.

For calculations of occupied Z_D slices let the weighted actual operator on W be

    M_i(w)=Σ_l λ_l a_{li}(w)q_l + λ_i J_iπ_D(w),

where all non-anchor λ_l=0. This exactly describes the weighted owner contributions to the representation of w⊗v_i. For a primary j∈P_h, its target incoming mark has z_j=e_j=v_j−ε v_a with a=a_h. The derivative of its source kernel relation, up to common sign, is

    M_j(w_j)⊗v_j−ε M_a(w_j)⊗e_a.

At occupied target z_j eliminate its pivot q_j⊗v_j using c_j=φ_j(M_j(w_j))/φ_j(q_j), and then subtract in T_{w_j}^{mat}+S_R at z_j. The remaining vector is exactly the class of

    ε [M_j(w_j)−c_j q_j−M_a(w_j)]⊗e_a.

If h=0, e_a=e_H, already missing: output confined to that summand modulo q_H. If h≥1, e_a=z_a−f_h: eliminate its own pivot q_a⊗v_a=q_a⊗e_a by subtracting the appropriate φ_a/q_a ratio from the bracket, then subtract the occupied z_a part in target own span. Output confined to f_h, with W/S_R component in hyperplane ker φ_a. This confinement holds for **all actual λ rates**, not only a single-owner specialization.

Now set only λ_a=1 among actual rates. Since w_j∈H_{a,j}, a_{aj}(w_j)=0, hence M_j(w_j)=0 and c_j=0; M_a(w_j)=a_{aa}(w_j) q_a+J_aπ_D(w_j). For h=0 its projected class modulo q_H is ±ε J_Hπ_D, independent across primary j by (a),(c). For h≥1 its radial q_a part is eliminated at pivot a; projected value in ker φ_a is, up to sign ε, the class of J_a π_D(w_j) minus its φ_a/q_a ratio times q_a. This map from J_a to ker φ_a on W/S_R is an isomorphism: quotient by q_a is iso by (a), and projection along q_a to ker φ_a is iso because φ_a(q_a)≠0. Hence p_h≤L such outputs independent, giving a nonempty rank-open in the SAME actual λ space for each primary group. If p_h=L, it spans that entire ker φ_a.

## 7. The real extra missing direction from a radial relay

For a group h with extra relay r_h, consider its actual kernel relation from §5 using filler coefficients β_j. Let γ_i denote the signed coefficients on these group labels (one at r_h, −β at fillers). All these e_i=v_i and z_i=e_i+f_h. Its own representation has occupied contributions at e_i from γ_i w_i and one missing radial R_h⊗f_h in S_D⊗Z. Therefore weighted actual motion delivers (up to common sign)

  Σ_{i∈F_h∪{r_h}} γ_i M_i(w_i)⊗e_i + D_λ(R_h)⊗f_h,

where D_λ:S_D→S_D diagonal weights λ_l in the actual q_l basis describes radial contributions. Reduce each occupied z_i of e_i=z_i−f_h using its pivot q_i⊗v_i=q_i⊗e_i and then target own tangent span; every remaining component is in f_h. Thus this output is **confined to its own missing f_h for all λ**, even with other anchors moving.

Specialize to only λ_H=1. All group labels w_i satisfy H_{H,i}; since i≠H, M_i(w_i)=a_{Hi}(w_i)q_H=0. Hence the above class is exactly

   a_{HH}(R_h) [q_H]⊗f_h.

This is nonzero outside primary hyperplane ker φ_{a_h} because a_{HH}(R_h)≠0 by (d) and φ_{a_h}(q_H)≠0 by (b). Unlike at e_H, the vector q_H is not identified with zero in f_h. This establishes a genuine extra rank-open in shared λ-rate space, with no assumption on relative conormals or generic triple intersections.

## 8. All simultaneous rates and final rank

The primary rank-open for each group and extra nonzero-outside-hyperplane open are all nonempty in the SAME true physical anchor-rate affine space. Their finite intersection is nonempty. By exact confinement to actual direct summands, the selected primary/relay kernel relations now have independent projected images: each primary group p_h independent in its specified hyperplane (or e_H slice), extra relay one outside it. Total R0=min(K,Q), which suffices for full maximal projected rank between original kernel and cokernel. When K=0 this is immediate without a move. When K≤Q all true kernel basis relations selected; when K≥Q the full target cokernel is filled, including the u extra directions. Perfect crossover K=Q covered by both arguments.

Apply actual Schur pivot lemma to the original raw ordinary tangent matrix along the simultaneous genuine binary owner movements with fixed suitable λ and small finite parameter τ. Original source block full, target has exact Q coker, original global kernel K, and projected derivative rank min(K,Q). Hence rank min(p1 F,2NC), generic by nonzero minor. The uniform p0,p2 ranks of §1 plus this actual mixed p1 prove both adjacent critical ranks for every displayed u, and all ordinary ranks by deletion/append.

This is a full interval, not just the fixed C=N−L source. The extension depends on the actual elementary unbalanced core independence and the arithmetic H−Lu≥0; beyond the displayed upper C (where ordinary count can exceed H), no conclusion from this source.
