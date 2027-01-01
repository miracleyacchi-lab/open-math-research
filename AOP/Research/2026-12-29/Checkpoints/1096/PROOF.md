# Arbitrary-factor extension of an actual projected normal frame, by cylindrical pure rosters and literal moved-owner Schur poles

2027-01-01. New mathematical proof candidate for independent audit. This is stronger than the earlier central-only auxiliary-count threshold: **no upper restriction on new factor dimension**. It consumes an actual geometric normal-frame assertion that can be established in lower core formats. No Lean, no unrestricted secant classification. Together with the cyclic base it yields broad prescribed-dimension near-unbalanced ordinary and a new exact mixed leaf for arbitrary order.

## 1. Precise extension property and corollary

Let X be the Segre product of any finite list of vector factors each dimension at least2, with tensor ambient M dimension P, projective dimension G=Σ(d_i−1)≥3, and put H=G+1,r=P−H. Define NormalFrame(X) to mean:

There exist r actual nonzero pure marks p_i spanning an r-dimensional S⊂M, such that in W=M/S (dimension H), every true projected affine tangent U_i=image(T_{p_i} X_affine) has dimension G, and their actual conormal lines N_i∈W^* span W^*.

By rank openness and permutation symmetry, this then holds generically on actual independent labelled pure product, and every H-subset of conormal lines is generically independent; indeed at least one such subset independent, hence each via permutation, finite intersection. Necessarily r≥H. Here T_p denotes actual affine tangent (dimension H including p), not arbitrary subspace.

**Extension theorem:** If NormalFrame(X) holds with G≥3, then for EVERY integer D≥2, NormalFrame(X×P^{D−1}) holds, with P'=DP, G'=G+D−1, H'=H+D−1, r'=DP−(H+D−1). There is no bound D−1≤r−H.

**Immediate scope:** cyclic Fourier normal-frame sources SHA0e77f06618f988a0b24656260c12af6b2b80687bd2a9ee936d086d08b8866daa and SHA50198dbdd40d046c8fa417fbb717978e90711b116a07a28343dc33e83b0d9a5b give bases (A,B), A≥4,B≥max(A,6). Hence any core list containing such a pair (other actual factor dimensions arbitrarily ≥2, any order) satisfies NormalFrame by adding one actual factor at a time. Also base (2,2,2): take its four coordinate even-parity binary words as actual pure marks. Quotient coordinates four odd-parity words. Each even word's literal tangent star has exactly three neighboring odd words after radial removed, normal is coordinate of unique omitted odd word (bitwise complement), distinct, so genuine normal frame H=r=4. Thus every core containing at least three binary factors also covered with arbitrary remaining factors. Further bases may enlarge scope; these statements alone do not assert every core. In three-factor overlap, Chiantini–Ottaviani arXiv:1103.2696 Proposition 5.3 (https://arxiv.org/abs/1103.2696) already covers the endpoint C=(A−1)(B−1). The original AOP arXiv:math/0607191 Theorem 4.4 gives the unbalanced range. We do not count overlap as new classification. Our normal-frame mechanism, below-boundary intervals and arbitrary-factor induction are the actual present statements.

For ANY such core with parameters P,G,H,r, and any extra distinguished factor dimension C≥1, actual mixed terminal with t ordinary owners and w distinguished-axis radial auxiliary fibers, t+w=r, no other aux, has exact rank min(PC,Cr+tG). Same literal Gale proof in short source SHA07797111b12f88f8f79afebcd39be1f6b6b318a734913963862c6f7837b1635a uses only properties in NormalFrame, no number-of-factor assumption. For ordinary all ranks, for every C in [floor(rG/H),r] neighboring ranks and all others expected by exact proof §§7 below. This covers growing order and arbitrary minimum including 2 in stated cores, not all AOP.

## 2. Generic actual linear sections used for physical extra words

We need actual pure bases of a generic hyperplane and a generic codim2 linear section of X. Work over complex numbers. X smooth irreducible projective nondegenerate, dimension G≥3. General hyperplane F cuts smooth irreducible Y of dimension G−1≥2; then a general second hyperplane ψ cuts smooth irreducible Z=Y∩ψ of dimension G−2≥1. Classical Bertini for the embedded projective variety, e.g. Stacks Project Lemma 33.47.3 (smoothness, https://stacks.math.columbia.edu/tag/0FD6), Remark 37.32.4 and Section 37.32 (smooth and irreducible, https://stacks.math.columbia.edu/tag/0G4G and https://stacks.math.columbia.edu/tag/0G4C). Apply again to Y embedded in its hyperplane. 

For completeness, section linear-span claim follows from elementary exact sequence: since F nonzero section of O_X(1) defining effective Cartier divisor Y, 0→O_X→O_X(1)→O_Y(1)→0. Global regular functions on irreducible projective X are constants. If a linear form vanishes on all points of Y, because Y smooth/reduced its restricted section zero, hence on X it is constant times F. Nondegenerate X means ambient linear restriction injective. Thus Y spans its actual hyperplane. Likewise on smooth irreducible projective Y, for ψ section defining reduced Z, same exact sequence and constant global functions imply Z spans the actual codim2 linear intersection. In particular actual pure cone points in it span the full vector subspace ker F∩ker ψ, and can choose P−2 independent such vectors. These are literal Segre labels. No arbitrary generic bases outside actual variety. This uses no strong general-position assertion about sections beyond Bertini and exact sequence.

We must prescribe a pure p∈Y with ψ(p)=1 (nonzero) and select F in hyperplanes through p. For fixed nonzero pure p, such a good F exists by transitivity of product GL on projective Segre: choose an ordinary good hyperplane and some point in its section, move it to p by actual factor automorphisms. Good hyperplane sections form nonempty Zariski open in the hyperplane parameter family (Bertini smoothness/geometric irreducibility; standard family openness in proper flat sections). Alternatively for Segre the regular two-form Koszul sequence twisted by O(1,...,1) has kernel generated by F,ψ since H^1(O(-1,...,-1))=0 by the Künneth formula and O(-1) on each projective factor; the reduced-section span conclusion above is the same. Thus good F in p^⊥ is also nonempty open. For fixed such F,p, generic ψ with ψ(p)=1 gives good second section: an open of all ψ with ψ(p)≠0, scale to value1. If F and ψ vary jointly under those affine constraints, goodness is likewise a nonempty open on their product parameter space. The F,ψ choices made to witness pole determinants below can first use arbitrary linear forms satisfying prescribed evals, then intersect the section-good nonempty opens; no need degenerating limit itself have a good section. Equivalently along a line F(η)=F^0+ηF^1 chosen with F^1 good and generic ψ, the line is not wholly in the non-good closed set, so good for generic small nonzero η. 

## 3. Common genuine input marks and actual quotient chart

Take actual generic r old core p_i witnessing normal frame, with S independent. Choose an H-label subset I whose true conormals N_i form basis of S^⊥, identify W^*=S^⊥. For a generic additional pure p, require

    S ⊕ T_p = M.                                      (1)

This is a nonempty rank-open on the shared product of old p_i and p: fix any nonzero pure p, its true T_p width H, pure products span M/T_p of dim r, so choose r actual independent projected pure points. Intersect with normal-frame conditions on old p_i (product irreducible). Thus we may fix generic common old p_i for which a nonempty open of extra p satisfies (1). Let π_p:M→T_p be actual linear projection along S. Also require for each new p that all chosen N_i(p) nonzero (nonempty as pure products span M and N_i nonzero). Then p∉S. 

Let extra actual factor E have basis e_0,...,e_{D−1}. In central word e_0 place all old r pure marks p_i⊗e_0. For each w=1..D−1 choose a genuine pure p_w satisfying (1) and selected generic nonvanishings. Choose a linear form F_w with F_w(p_w)=0, all F_w(p_i)≠0, and section-good as §2. Choose ψ_w with ψ_w(p_w)=1 and good codim2 section. Choose P−2 actual independent pure points q_{w,j} in ker F_w∩ker ψ_w. Together p_w and these points span ker F_w (dimension P−1). Place q_{w,j}⊗e_w, and place marked p_w⊗(e_w+ε e_0). This is the ONLY actual radial motion per noncentral word. At ε=0 direct sums give r+(D−1)(P−1)=r' independent literal pure radials; indeed triangular keeps independence for all ε. Their actual annihilator consists exactly of forms in M^*⊗E^*, described by block coefficients

    G_0 = F_0 ∈ S^⊥,
    G_w = α_w F_w − ε F_0(p_w) ψ_w,   w≥1.            (2)

Proof: central radial conditions force F0∈S^⊥. In word w annihilate P−2 actual q basis, so G_w in span{F_w,ψ_w}; moved radial condition G_w(p_w)+εF0(p_w)=0 fixes ψ coefficient because ψ_w(p_w)=1,F_w(p_w)=0. Conversely these are all actual radial conditions. Dimensions H+(D−1)=H' exactly. This is a true quotient dual coordinate chart (F0,α), not extra independent fiber data.

For a central owner p_i⊗e0, its literal affine core tangent imposes annihilation of F0 on T_{p_i}; its actual E-arm imposes G_w(p_i)=0 at EVERY word w. Since F_w(p_i)≠0, unique normal up to scale, after common scaling a_w=α_w/ε for ε≠0:

    central normal N_i' = (N_i, f_w(i)_{w=1..D−1}),
    f_w(i)=N_i(p_w) ψ_w(p_i)/F_w(p_i).                (3)

This gives true projected tangent width H'−1=G'. No artificial tangent arms or generic projection assumption.

## 4. Actual shifted-owner normals and exact Schur quotient

For each moved owner p_w⊗(e_w+ε e0), its E-arm requires G_0(p_w)=0 and all G_v(p_w)=0. For v≠w require F_v(p_w)≠0 (generic; later approaching one zero only in a pole limit). Its core tangent arm requires (G_w+εF0)|_{T_{p_w}}=0. Since F0(p_w)=0, formula (2) gives G_w=α_w F_w. By actual complement (1), there is a unique L_w∈S^⊥ such that L_w|_{T_{p_w}}=F_w|_{T_{p_w}}, namely L_w=F_w∘π_{p_w}. In particular L_w(p_w)=F_w(p_w)=0. The core tangent condition thus forces ε F0=−α_w L_w, no other F0 possibilities. Normalize α_w=ε; then F0=−L_w. Remaining E conditions give α_v/ε=−L_w(p_v)ψ_v(p_w)/F_v(p_w). Hence actual shifted-owner normal line unique, scaled coordinate vector

    M_w'=(-L_w, g_v(w)),
    g_w(w)=1,
    g_v(w)=−L_w(p_v) ψ_v(p_w)/F_v(p_w)   (v≠w).     (4)

All actual conditions checked: F0(p_w)=0 from L_w, G_w(p_w)=0 actual moved radial, ordinary core tangent exactly as above, every other E arm literal. Thus every chosen moved owner true projected tangent width G'. No assumption on other noncentral owners at this specialization.

Use H central normals from basis I, write L_w=Σ_{i∈I} c_{wi} N_i (coeff depend linearly on F_w, finite). Add that combination of central normal columns to each moved M_w' to eliminate its F0 part. Remaining (D−1)×(D−1) exact Schur matrix B with rows v, cols w:

    B_{vw} = g_v(w) + Σ_{i∈I} c_{wi} f_v(i).         (5)

We prove determinant nonzero on actual F_w,p_w,ψ_w. Note central parts (3) only have denominators F_v(p_i) and are finite in limits as long those nonzero; moved offdiagonal has additional actual denominator F_v(p_w). This distinction drives true pole repair.

### D=2 (one additional word)

Matrix (5) scalar 1+Σ c_{wi} f_w(i). Since p_w∉S, the H central basis-labelled core vectors p_i (i∈I), together with p_w, are independent in M. Thus the allowed affine space ψ_w(p_w)=1 permits all independent choices of ψ_w(p_i). In particular choose them all 0 at a witness, giving scalar1. This is a nonempty open rank condition; intersect with ψ section-good as §2, even if witness section itself not good. F generic through actual p_w, all denominators old p_i nonzero, (1). Therefore actual determinant nonzero on literal parameter product and there is a good pure basis section for that same data. No size threshold.

### D≥3 (two or more other words): make actual offdiagonal poles a permutation

Let m=D−1≥2 and choose derangement σ of 1..m, e.g. one m-cycle. Choose all p_v generic genuine pure points simultaneously with:
- (1) for each; p_v≠p_w projectively, p_v∉T_{p_w} for v≠w.
- π_{p_w}(p_v) not proportional to p_w for v≠w.
- for distinct v,w, no p_i (old central) and no p_u (third noncentral u distinct v,w) in span(p_v,p_w).

All these are nonempty opens on common old generic data and extra actual pure product. Indeed fixed T_p proper subspace (r>0), pure products span M so generic other p avoids it; π_p onto T_p has H>1 and preimage of line p proper, so spans criterion yields avoidance; for any fixed existing vector, generic independent pair avoids spanning it (fix one not proportional, choose other outside their 2-plane). Finite intersection and rank-open charts. 

Temporarily choose F_v^0 in annihilator of span(p_v,p_{σ(v)}). Impose all evals F_v^0(p_i)≠0 (central), and F_v^0(p_w)≠0 for w not v or σ(v). Nonempty because above avoidance. Crucially also require for each v, with w=σ(v),

    L_w^0(p_v)=F_w^0(π_{p_w}(p_v)) ≠0.             (6)

This is possible simultaneously in the same hyperplane parameter product: F_w^0 is constrained to annihilate p_w and p_{σ(w)}. Since p_{σ(w)} outside T_{p_w}, span(p_w,p_{σ(w)}) intersects T_{p_w} exactly the line p_w. But π_{p_w}(p_v) lies in T_{p_w} and not proportional to p_w, hence not in that span. Therefore eval (6) nonzero on some and generically on this linear subspace. Even if σ(w)=v (transposition), same argument applies because p_v outside tangent. Each constraint is proper linear exclusion; finite intersection nonempty. No arbitrary generic conormal relative positions. 

Now choose F_v^1 generic with F_v^1(p_v)=0, F_v^1(p_{σ(v)})≠0; set

    F_v(η)=F_v^0+η F_v^1.

Pick ψ_v generic actual linear form with ψ_v(p_v)=1, ψ_v(p_{σ(v)})≠0, and section-good for F_v^1. All generic conditions intersect, as §2. For small generic nonzero η good sections at F_v(η); choose after making Schur determinant nonzero. Actual central denominators F_v(η)(p_i) stay nonzero, all cross denominators F_v(η)(p_w) nonzero at η≠0, and L_w varies linearly with η. In row v column σ(v), term g_v in (5) has simple pole

    − L_{σ(v)}^0(p_v) ψ_v(p_{σ(v)})
         /(η F_v^1(p_{σ(v)}))

with nonzero coefficient (6). All other terms of same row finite, including central correction sum, diagonal, and all other columns (denominators finite). Hence η B tends to weighted permutation matrix for σ, invertible. Thus det B nonzero for some generic small η≠0, with good sections. Then for each actual F_v(η),ψ_v select literal pure basis q_{v,j} of their section as §2, which realizes chart (2) with same data. There is NO need to realize section basis at singular η0. Pick any ε≠0; all chart computations exact, Schur rank independent of ε after common α/ε scaling. This proves simultaneous full H' span from H central plus m shifted owners. 

## 5. All-owner generic rank, label symmetry, induction

At the constructed tuple full actual radial rank and unique normals for H+m selected literal owners, their normals span H'. Thus a rank-open in full actual product (requiring only those owner's local projected dimensions G') is nonempty. Others at this specialization might have lower widths; we do not treat their possibly extra conormal vectors as free. For each actual owner a in entire r' roster, its true generic projected width G' is a separate nonempty open: fix any actual pure owner q, true tangent width H', quotient ambient/T_q dim r'; choose r'−1 other generic pure marks independent modulo T_q since actual pure products span quotient. Together with q radial, span S' dim r', intersection S'∩T_q=line q, hence projected tangent width H'−1. Thus generic all owner widths G', simultaneously with full selected normal frame open on irreducible labelled pure product. Consequently NormalFrame for full actual Segre product, and label permutation yields every H' subset generically independent. No unverified generic relative position.

Iteration consumes earlier full NormalFrame property only, actual last-factor dimension arbitrary. r'≥H' automatically here: number selected H+m≤r' (P large and r≥H), or r'−H'=D P−2H−2(D−1)=(r−H)+(D−1)(P−2)≥0. Thus next step's central basis exists. All G≥3 preserved. No finite sequence of dimension case computations; a uniform induction with arbitrary D.

## 6. Exact mixed terminal at n=r and geometry scope

For any NormalFrame core (arbitrary number of actual factors), choose r actual pure marks, t ordinary and w radial auxiliary, t+w=r, distinguished last factor C. Entire C⊗S radial dim Cr actual. Remaining t actual U_i hyperplanes with generic normals every ≤H subset independent; if C≥t actual independent z_i ⇒ rank tG. If C<t, K=t−C true last mark kernel basis g of size t×K, projected source relation identified with v_a∈W (a=1..K) satisfying t equations Σ_a g_ia N_i(v_a)=0. Give g coordinate rows in K groups of H if KH≤t, or partition t into K nonempty groups ≤H if KH≥t, genuine uniform normal bases prove row rank min(t,KH). Full-rank g realized as actual matrix Z kernel via quotient, generic nonzero labels. Hence true residual rank min(tG,CH), actual rank min(PC,Cr+tG). This is the same exact proof as cited marked threshold, no hidden dependence on two core factors; literal nonradial tangent at a pure product of ANY order has width G after own radial quotient. It is one below known high radical condition r+1, not all marked profiles.

## 7. Full adjacent ordinary near-unbalanced rank interval, arbitrary number factors

For ordinary t=r,w=0, rank expected for all C by §6. Set C0=floor(rG/H), C1=ceil(rG/H).

- If perfect C0=C1 and C=C0, rank at r both full and independent, all lower by actual owner subset, higher append actual.
- If nonperfect C=C0, K=r−C=ceil(r/H), actual excess KH−r ∈(0,H). At upper r full. To delete one ordinary i: constrain Gale source u_i=Σg_ia v_a=0. Witness g_i=e_K, choose H distinct other labels per each remaining K−1 groups (r−1≥(K−1)H). These independent normals force all v=0. Thus actual kernel restricted to owners other than i zero after projection by full original S; removing pure radial i only enlarges quotient, those projected columns still independent width G. Add true C(r−1) radial. Raw decrement C+G≥H, so r−1 true lower and r true upper.
- If C1≤C≤r and not perfect equality, owner r independent by §6. Add one genuine pure core q avoiding all old U_i in W (nonempty open on actual pure variety since N_i nonzero, pure spans W). New common radial quotient W/<q> dimension G, all old U_i onto; old z_i span C (C≤r), so full by r+1 actual points. Check 0<CP−r(C+G)=CH−rG<C+G because (C−r)G<G. Thus r floor,r+1 ceil; all other ordinary counts by monotonic subset/append.

This proves every ordinary rank expected in near-unbalanced interval C0≤C≤r for all core formats established by induction. Uses complete literal labels and no generic projected subspace assumption. Does not assert remaining balanced range C<C0, arbitrary mixed nonradial auxiliaries, or AOP all formats. 

Evidence: pure mathematical proof, no new rank sweeps. Primary standard Bertini references recorded in §2. Independent peer audit requested, with special attention to generic section spans, actual moved-owner restriction iso, offdiagonal pole nonvanishing, and simultaneous rank-open including nonselected owners.
