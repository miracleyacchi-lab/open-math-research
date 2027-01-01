# Actual cross-tree mixed transfer, second-level balanced packing in C=3 two-auxiliary problem

Paper-level partial extension of actual forest/Cauchy gate f2e78955374a3ba633eea6fba85c3f94b10be9da67eb93beb24bac03f4891c53. New explicit cross-component geometry for strict rounding case, including genuine unbounded perfect marked family. All physical labels retained, no free arbitrary scalar-map entries. Still not arbitrary full C3/AOP and not Lean.

## 1. Centered forest and real mixed modes

Actual dims (a,b,3), t=w=0, u=b+u', v=a+v', 0<u'<b, 0<v'<a; boundary heavy covered separately. Use first b A and a B labels as prior forest: real basis marks e_j/e_i and true last-factor X_i=(1,1/α_i,0), Y_j=(1,0,1/β_j). Choose α_i distinct positive, β_j distinct positive with all distinct-set sums unequal (powers of2). Same two independent marks per cell, conormal residual scalar S_ij with evaluation S_ij (z0−α_i z1−β_j z2). A' extra forest labels z=(0,−1,−1), marks e_parent−e_child, tie (α_i+β_j)S_ij = T_{i,h} per component. Choose balanced q=b−u' actual components, sizes k or k+1. Let m #small components size k, n #large size k+1. Both positive in strict rounding. Suppose a=k v'+s, 0<s<v'; r=v'−s>0. If not strict, original forest gate already gives exact. (k>=1 as q<=b.) We split actual A indices into s groups I each size k+1 and r groups J each size k, disjoint, total a. For each group I one of the v' actual B' extra labels has x-mark all ones on I and zero elsewhere, true last mark z=(1,−θ_I,−θ_I). For group J another B' label with x support J, z=(1,−φ_J,−φ_J). Parameters θ,φ nonnegative rational, include 0. Then its actual evaluation coefficient on forest variable in column j is
    h_j^θ(x)=θ+1/(x+β_j)  (where x=α_i of its support).
Similarly h^φ. For θ>=0, any square submatrix of h evaluations at distinct positive x and β full rank: ordinary Cauchy matrix C invertible, det(C+θ11^T)=det C*(1+θ Σ entries C^{-1}1). To see sum inverse entries equals sum evaluation points + sum poles, use rational interpolation r(z)=Σ c_l/(z+β_l) taking value1 at square's x_l. Then 1−r(z)=∏(z−x_l)/∏(z+β_l), compare coefficient of 1/z. Positive sum gives nonzero. Rectangular min rank by square submatrices. Thus each small component has actual kernel dim s (one scalar mode per I) and no cokernel; each large component actual cokernel dim r (one per J) and no kernel. Original B' equation rank R0=aq−m s=b v'−n r. Desired remaining gain min(ms,nr) gives expected rank. Actual forest alone leaves m s residual conormal; universal raw lower (m s−n r)_+.

## 2. Two physical moves and exact kernel/coker charts

Use two separate genuine perturbation parameters ε,δ. First perturb each actual small group J x-mark by adding ε η_{J,I} to a selected index i0(I) in every large group I (same physical direction vector may have all these components); large B' marks unaltered, their z as above. Here all η free actual scalar coordinates. At ε=0 actual small/large component ranks are maximal by size, hence persist near 0; explicit analytic bases described below. 

In each target large tree T choose one actual leaf j (non-root exists). Perturb its A' tree-edge B mark e_parent−e_j by δ Σ over source small components S of λ_{T,S} e_root(S). Keep its true last mark (0,−1,−1). In actual rescaled variables the leaf equation becomes T_j=T_T+δ Σ λ_{T,S} T_S (sign absorbed into λ), all other forest ties unchanged. Exactly independent edge constraints retained. Source small components unchanged, target leaf only, no fictitious common-rate clones. Thus B' equation matrix on root variables after forest is exactly original block diagonal (by components) plus δ routed source→target leaf blocks. Each source-target λ independent coordinate of corresponding actual leaf mark. For fixed ε true projected δ derivative from small-component K to large-component Q is pairing of actual source relation and target equation relation, with coefficient calculated next.

## 3. Rational interpolation formula for one pair of modes

Use disjoint source component S size k, target T size k+1, chosen target leaf j∈T. Let P_S(z)=∏_{l∈S}(z+β_l), P_T analogue, s0=Σ_{l∈S}β_l, t0=Σ_{l∈T}β_l, y=β_j. Write I(x large group size k+1), J(small size k) for actual disjoint support index sets. A_I(z)=∏_{i∈I}(z−α_i), A_J likewise; A0=Σ_{i∈I}α_i, B0=Σ_{i∈J}α_i, x=α_{i0}. All products distinct roots. Δ=t0−y−s0≠0 because sets T except j and S disjoint k-subsets and powers2. Normalize source mode z_i on I to have sum1, annihilating h_l^θ(α_i) for each l∈S. Exact
    z_i = P_S(α_i)[1+θ(A0+s0−α_i)]/A_I'(α_i).
Proof define R(z)=Σ_i z_i/(z−α_i). Numerator N=θ A_I+P_S[−θ z+1+θ(A0+s0)] has degree<=k and leading coeff1 (highest terms cancel, check next coefficient). At −β_l it gives R=θ, proving annihilation; simple-pole residues give formula. For l=j outside S,
    F_j := Σ_i z_i h_j^θ(α_i) = −P_S(−y)[1+θ(A0+s0+y)]/A_I(−y).
 
Normalize small-mode target relation c_l on T by sum1, annihilating h_l^φ(α_i) for all i∈J. Rational function
    w_T(z)=Σ_{l∈T} c_l h_l^φ(z)
          = A_J(z)[1+φ(z+B0+t0)]/P_T(z).
Equality: zeros J, constant at infinity φ, coefficient1/z=1; residues explicit
    c_j=A_J(−y)[1+φ(B0+t0−y)]/P_T'(−y),
sum1 by expansion. True relation dim1 per J. 
 
Let d_j^θ(x) be coefficients expressing unit coordinate at index i0 in basis of target functions h_l^θ evaluated on I; all square invertible. For θ=0 the interpolation rational function is
    g0(z)=P_T(x)/A_I'(x) * A_I(z)/[(z−x) P_T(z)],
whose evaluations at I give delta. Its leading 1/z coefficient D0=P_T(x)/A_I'(x). For general θ, g=g0+c A_I/P_T with c=θ D0/[1+θ(A0+t0)]. This preserves evaluations and ensures constant at infinity equals θ times 1/z coefficient, hence in span h_l^θ. Residue
    d_j^θ(x)= D0 A_I(−y)/P_T'(−y)
          * [−1/(x+y)+θ/(1+θ(A0+t0))].
 
Finally R_j^φ(z)=h_j^φ(z) minus its interpolation in span of h_l^φ (l∈S) at J's k points, so vanishes there. Exact
    R_j^φ(z)= [ P_S(−y)/(A_J(−y)(1+φ(B0+s0))) ]
          * A_J(z)[1+φ(z+B0+s0+y)] / [P_S(z)(z+y)] .
Indeed residual rational function has poles S and j, vanishes J, constant φ times 1/z coefficient, residue1 at −y; these requirements determine polynomial numerator (degree<=k+1), and interpolation matrix invertible. 
 
At ε perturbation of small x_J by η at index i0 in I, the source K mode I remains z on I (large x fixed), and each induced J component solves invertible source square: its h_S^φ evaluations cancel εη z_{i0} h_S^φ(x). Hence the small-label actual eval in target j on that mode equals εη z_{i0} R_j^φ(x). The target relation mode J remains c_l on its own rows by actual J coordinate conditions; the induced large group I coefficients are −εη w_T(x) d_l^θ(x) to cancel actual extra mass at i0. Other groups superpose linearly; no source/coker independence assumption. Thus on leaf perturb physical derivative the actual paired entry (target mode J, source I) divided by εηλ equals
    −w_T(x) d_j^θ(x) F_j + c_j z_{i0} R_j^φ(x).
All labels actual and shared; formula exact to first order (indeed the described corrections linear in ε).
 
Only two special physical choices are needed:
* θ=0 on all large groups, φ>0 on small groups. Substitution gives
    D_pair = Dbase * Δ * φ² / [1+φ(B0+s0)].
* φ=0 on all small groups, θ>0 on large groups. Substitution gives
    D_pair = −Dbase * Δ * θ² / [1+θ(A0+t0)].
where
    Dbase=A_J(x) P_S(−y) / ( A_I'(x) P_T'(−y) )
nonzero. For the first, two terms simplify with common factor Dbase/(x+y):
    −[1+φ(B0+t0+x)] 
    + [1+φ(B0+t0−y)] [1+φ(x+B0+s0+y)]/[1+φ(B0+s0)]
  = (x+y) φ² Δ/[1+φ(B0+s0)].
For the second common factor Dbase, difference is
    −θ + θ [1+θ(A0+s0+y)]/[1+θ(A0+t0)]
  = −θ² Δ/[1+θ(A0+t0)].
All denominators nonzero as positive parameters. With both θ=φ=0 cancels, explaining why identical extra last marks can fail. This is essential actual physical distinction.

## 4. True mode-matrix families and second-level rounding gate

For θ=0 choose positive φ_J so p_J=1/φ_J+B0 mutually distinct (possible arbitrary large positives). Then D_pair factor separates:
    scalar C_{T,S}=P_S(−y) Δ/P_T'(−y) (nonzero per ordered component pair and chosen target leaf);
    scalar A_J(x)/A_I'(x) * φ_J (nonzero per mode pair);
    Cauchy factor 1/(p_J+s0).
Choose actual λ_{T,S} and η_{J,I} rescaled by the first and second scalars respectively, so leading projected global transfer block from source component S (s modes) to target T (r modes) is exactly
    Λ_{T,S} diag_J(1/(p_J+Σβ_S)) M
with arbitrary actual parameter matrix Λ and M (M from η actual B' mark perturb). Parent physical coefficients used once; no arbitrary entry per block. Because components disjoint, S sums distinct. Partition r small-mode indices J among s source modes I in balanced groups sizes h_I=floor(r/s) or ceil, allowing empty. Choose M support exactly within that partition (entries1 there). Leading matrix then splits into independent I sectors. Sector I rows (T,J assigned I) and cols S have entries Λ_TS/(p_J+Ssum). Actual rank min(m,n h_I) possible: select each Λ row supported on its own disjoint source cluster subset size<=h_I, cover min(m,n h_I) indices, Cauchy submatrix full on each. For a different I, support witness may differ, but each maximal rank nonempty open on SAME freely varying Λ family; finite intersection nonempty. Thus true leading gain >=
    G_row=Σ_I min(m,n h_I).
 
For φ=0 choose θ_I>0 so q_I=1/θ_I+A0 distinct positive, normalize negative factor similarly. Blocks exactly Λ_TS M diag_I(1/(q_I+Σβ_T)). Partition s source modes among r target modes balanced sizes g_J. Same argument transposed (independent Λ column support) gives
    G_col=Σ_J min(n,m g_J).
These are two alternative true physical families, use max not sum. 
 
Two-parameter rank argument: at δ0 forest-root B matrix block diag with true rank R0 on common ε generic rank chart. Explicit analytic kernel/coker bases described above are regular at ε0. True leading ε coefficient of projected δ derivative has attained rank G_row or G_col. A nonzero minor in that coefficient gives rank at least that on nonempty ε-open (select small nonzero rational value avoiding zeros). Then actual δ leading Schur minor yields B-root equation rank >= R0+G for some actual ε,δ. Base labels and forest edge count unchanged, exact source-root parameterization persists. Thus true parent conormal <=m s−G. Universal lower (ms−nr)_+. If G=min(ms,nr), exact expected. In particular θ0 family exact whenever m<=n floor(r/s) or m>=n ceil(r/s); φ0 analogous n<=m floor(s/r) or n>=m ceil(s/r). Divisibility r/s or s/r suffices (including s=r). Both strict second-level rounding cases left unresolved by this gate; no defect conclusion. 
 
## 5. Genuine unbounded central perfect family and one small actual witness

For arbitrary h>=1 take a=b=5h, original C=3, u=8h,v=7h, t=w=0. Then u'=3h,v'=2h,q=b−u'=2h, balanced column groups k=2, m=n=h. a=2v'+h so s=r=h. Raw 5h*8h+5h*7h=75h²=ambient3*(5h)^2. First forest bound alone has mixed deficiency h² in BOTH orientations: symmetric row components a−v'=3h of sizes1,2 and u'=3h gives 3h<5h<6h. Actual second-level gate s=r, m=n gives gain h², full rank all h. This is true exact marked family, not assertion ordinary (unmarked) AOP family or novelty beyond all existing proof methods. By general no-ordinary two-aux reduction can consume these exact C3 terminals. 
 
Attached fixed h1 GF1009 physical aux chart witness uses actual base factors and tree edges, distinct α/β, large x label θ0, small label φ1 perturbed at selected large index, actual leaf y perturb. Verify root B matrix (10×10) and entire 75×75 original marked tangent/fiber matrix, nonzero mod1009 lifts integer point. Optional corroboration only; proof above symbolic every h and every stated sufficient mode gate. No unrelated tensor search. 
