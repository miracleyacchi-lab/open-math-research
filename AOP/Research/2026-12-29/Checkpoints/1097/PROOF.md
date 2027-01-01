# Actual normal frame for all variable cores (2,2,B), and universal near-unbalanced ordinary region for every order ≥4

2027-01-01. Mathematical candidate combining new 2-central-word construction with actual normal-frame arbitrary-factor extension. Independent audit required. This is not full AOP. All dimensions are vector dimensions; actual Segre factor labels throughout. No new large numerical rank runs.

## 1. Statement and dependencies

NormalFrame(X) as in source SHA9b2f0602e7a46eda8017a7422ef8f988cf0c268b5a05ab6fb7e9493a83757bc0: for ambient P, Segre projective dimension G, H=G+1,r=P−H, r genuine pure marks independent; every actual projected affine tangent a width G hyperplane in W=M/S (dimH), actual conormal lines span H on a common actual tuple. Then generic all ≤H conormal subsets independent, by rank openness and relabel symmetry.

**New theorem:** NormalFrame(2,2,B) for every integer B≥2. B2 parity frame elementary, B3 actual fixed raw witness in SHAb88a3d79349e0dfdca31b7f88bf7ec4fff13eff05c3248685d4807f0e3074166, B≥4 proved below by genuine two central binary matrix words and actual moved-owner Schur poles. 

Together with:
- cyclic normal frame all pairs A≥3,B≥4 (A≤B) from three sources SHA0e77f06618f988a0b24656260c12af6b2b80687bd2a9ee936d086d08b8866daa, SHA50198dbdd40d046c8fa417fbb717978e90711b116a07a28343dc33e83b0d9a5b and SHAb88a3d79349e0dfdca31b7f88bf7ec4fff13eff05c3248685d4807f0e3074166;
- three small triple bases (2,2,3),(2,3,3),(3,3,3) independently fixed raw integer witnesses in latter source;
- arbitrary added-factor extension NormalFrame(X)⇒NormalFrame(X×P^{D−1}) for ANY D≥2 from SHA9b2f0602e7a46eda8017a7422ef8f988cf0c268b5a05ab6fb7e9493a83757bc0 (G≥3),

these prove NormalFrame for EVERY Segre core of ≥3 factors of any integer dimensions ≥2 (proof §6). Hence universal near-unbalanced ordinary all-ranks region for every tensor order≥4, and exact marked threshold for same cores (§7). Prior known unbalanced and three-factor endpoint overlapping statements not counted as new classification. Full AOP outside near-unbalanced remains open.

## 2. Literal two central binary matrix words

Let M=C^2⊗C^2, coordinates p_ab, a,b∈{0,1}, basis e_ab literal pure. Projective core Segre of these two factors is smooth quadric of dimension2 in P^3. Additional actual B-dimensional factor E basis e_0,...,e_{B−1}. Total ambient P'=4B,G'=B+1,H'=B+2,r'=3B−2.

In actual E-word 0 place two pure marks e_00⊗e0,e_11⊗e0; S0 diagonal 2-plane in M. Word1 place e_01⊗e1,e_10⊗e1; S1 offdiagonal 2-plane. They are independent literal radials, S0⊕S1=M, W0^*=S0^⊥ offdiag linear forms, W1^*=S1^⊥ diag linear forms. Both dimension2, W0^*⊕W1^*=M^*.

For each word v≥2, choose generic genuine pure matrix p_v=x_v⊗y_v (all four actual coordinates nonzero, pairwise avoidance as below). Let F_v∈M^* generic with F_v(p_v)=0, F_v nonzero on all four central basis marks and on each p_w for w≠v in noncentral words (later a controlled simple-pole limit). Choose ψ_v with ψ_v(p_v)=1. For generic such F_v, ψ_v, the codim2 section ker F_v∩ker ψ_v is spanned by two independent actual pure matrices q_{v,1},q_{v,2}. Explanation: generic hyperplane F_v through p_v cuts smooth irreducible plane conic (choose a generic conic and use transitive GL action on pure matrices to see nonempty good open through fixed p_v). A general line ker F_v∩ker ψ_v in this plane is not tangent to conic, meets it at two distinct pure projective points, and these span the line. Normalize ψ_v(p_v)=1 (generic avoids p_v), so those q plus p_v form actual pure basis of three-dimensional hyperplane ker F_v. This is elementary reduced quadratic intersection, not an arbitrary-slice generic assumption. In any rank construction varying F,ψ, intersect with these good-section opens; only generic near pole data used, not singular limiting section.

Place q_{v,j}⊗e_v (j=1,2) and move marked p_v to actual p_v⊗(e_v+ε(e0+e1)). These are genuine rank-one labels of three factors. Total 4+3(B−2)=3B−2 radials independent (triangular from ε0). Their true common dual quotient chart is

    G_0=F_0∈W0^*, G_1=F_1∈W1^*,
    G_v=α_v F_v−ε(F_0+F_1)(p_v) ψ_v, v≥2.          (1)

Because actual q_{v,j} kill basis of codim2 and moved pure label imposes G_v(p_v)+ε(F_0+F_1)(p_v)=0. Thus H'=4+(B−2) parameters, no invented conormal directions.

## 3. Actual four central normal basis parts

At central owner e_00 or e_11 in word0, literal first-two-factor tangent arm at that core point projects to full M/S0 (offdiag 2), so F0=0. Actual E-arm requires F1 annihilate that pure e_ab, forcing one line in W1^* (diag). It also imposes G_v(e_ab)=0 for each v≥2, uniquely α_v=ε F1(p_v)ψ_v(e_ab)/F_v(e_ab). Thus for ε≠0 scaled chart a_v=α_v/ε, actual unique normal is (0,F1; a_v), where F1 line annihilates its diag e_ab. Two word0 owners give basis of W1^*. 

Analogously central word1 owners e01,e10: core tangent projects full into M/S1 (diag2), F1=0; E-arm imposes F0 respective offdiag-line, and a_v=F0(p_v)ψ_v(e_ab)/F_v(e_ab). They give basis of W0^*. Thus four chosen owners true projected widths G' and their actual normal central parts form explicit basis of M^*=W0^*⊕W1^*. For B=2 already H'=4 full, parity frame (same geometry). B≥4 next; B3 fixed physical normal frame separate small witness (no need single pole modification).

## 4. Moved owner actual core restriction isomorphism

Fix generic pure p=x⊗y with both coordinates of x,y nonzero. Its true affine matrix tangent T_p dimension3, annihilator line spanned by n_p=(-x_1,x_0)⊗(-y_1,y_0) (indices0,1). Let

    K_p=(W0^*∩p^⊥) ⊕ (W1^*∩p^⊥),

each summand one-dimensional (generic p has all entries nonzero), total dim2. Restriction K_p→(T_p/<p>)^* is ISOMORPHISM. Kernel would be intersection with <n_p>. But diagonal part of n_p evaluates on p as

    x_1 y_1 x_0 y_0 + x_0 y_0 x_1 y_1
    =2 x_0 x_1 y_0 y_1 ≠0

in characteristic zero; offdiagonal part opposite. In K_p both parts individually annihilate p, so n_p not in K_p. Hence restriction injective, dimension2 equal target. This proves exact physical rank without generic projective position. For any F∈p^⊥ there is therefore unique L∈K_p agreeing with F on T_p, linear in F. Split L=L0+L1 in the two prescribed planes.

For moved owner p_w⊗(e_w+ε(e0+e1)), actual E-arm imposes F0(p_w)=F1(p_w)=0, G_v(p_w)=0 every v. In particular (F0+F1)(p_w)=0. Actual core tangent (inside first two factors) requires

    [G_w+ε(F0+F1)]|T_{p_w}=0,
    equivalently [α_w F_w+ε(F0+F1)]|T_{p_w}=0.

By restriction iso, let L_w∈K_{p_w} match F_w; then F0+F1=−(α_w/ε)L_w uniquely. Normalize α_w=ε, and for v≠w use G_v(p_w)=0 ⇒ other a_v fixed. Thus actual shifted normal unique, central part −L_w, scaled auxiliary coordinates

    g_w(w)=1, g_v(w)=−L_w(p_v) ψ_v(p_w)/F_v(p_w)  (v≠w).      (2)

Exact every true tangent arm and radial condition. Other noncentral labels' local projected widths not needed at special witness; generic proof later.

## 5. Offdiagonal pole permutation on B−2 moved owners

Let m=B−2≥2, choose derangement σ of these words (one m-cycle). Fix generic actual p_v with all coordinates nonzero, pairwise distinct, p_v outside T_{p_w} for v≠w, no other p_u or central e_ab in span(p_v,p_w). Also require for every w and v≠w that some element of K_{p_w} has nonzero evaluation at p_v. These are finite nonempty opens in actual independent pure variables: T_{p_w} proper and nondegenerate Segre spans M; span of two generic pure points avoids any fixed other point and generic third; K_p nonzero and pure span, so its common annihilator proper, choose pure p_v outside. The latter includes nonzero pairing needed next.

The linear map F∈p_w^⊥→L∈K_{p_w} is matching restriction to T_{p_w}; for any p_v, evaluation functional L(p_v) can be written F(ρ_{wv}) where ρ_{wv} is some lift in T_{p_w} of the vector of T_{p_w}/<p_w> dual to L↦L(p_v) under the restriction iso. Explicitly use inverse of restriction, then its dual on the evaluation of p_v; no arbitrary extension. Its class nonzero by chosen eval avoidance, so ρ_{wv} not proportional to p_w. Since p_{σ(w)} outside T_{p_w}, span(p_w,p_{σ(w)}) intersects tangent exactly line p_w. Thus ρ_{wv} not in that span, including v=σ(w) or σ(w)=v. 

Choose F_w^0 generic in annihilator of p_w and p_{σ(w)}. All F_w^0(e_ab)≠0, and F_w^0(p_v)≠0 for v not w,σ(w), by pure pair span avoidance. Also require for w=σ(v), L_w^0(p_v)=F_w^0(ρ_{wv})≠0; possible by previous tangent line argument. All are finite proper hyperplane exclusions on chosen F_w independent linear spaces. Choose F_w^1 generic in ann(p_w) with F_w^1(p_{σ(w)})≠0, and set F_w(η)=F_w^0+η F_w^1. Choose ψ_w generic with ψ_w(p_w)=1, ψ_w(p_{σ(w)})≠0 and good codim2 section with F_w^1. For generic small nonzero η, section good (nonempty open along this line, F_w^1 good at infinity). Actual q pure basis then available (§2). 

Eliminate central parts of moved normals (2) by linear combination of four central basis normal columns from §3. Coefficients finite because their central vectors fixed basis and L_w linear in F_w. All central auxiliary coordinates finite as η→0 (denominators F_v(e_ab) nonzero). Hence Schur m×m matrix B has exactly one simple pole in row v,col σ(v):

    −L_{σ(v)}^0(p_v) ψ_v(p_{σ(v)}) /(η F_v^1(p_{σ(v)})),

nonzero; every other entry finite. Scale rows by η, limit weighted derangement permutation invertible. Choose small nonzero η giving nonzero determinant and good sections simultaneously. Actual ε≠0 arbitrary. Thus same actual radial quotient has H'=4+m genuine normal vectors from four central + m moved owners forming full basis; those selected actual projected widths G' established. As in general extension theorem, for all other owners the true generic projected width G' follows separately: for fixed owner pure q, its true tangent dimH', remaining r'−1 independently variable pure labels span generic independent projections modulo T_q (pure spans quotient of dim r'). Thus each width full on nonempty open, all intersect with selected normal-span rank open; permutation symmetry gives generic every H'-subset independent. Actual NormalFrame(2,2,B≥4) proved. 

## 6. Universal normal frame for ALL core lists with ≥3 actual factors

Let arbitrary list d_1,..,d_k≥2, k≥3. No equal-dimension or sorted-order assumption, permute factors freely. Use one actual base among:
1. At least two factors ≥3 with one ≥4: choose that pair, sorted A≥3,B≥4. Covered by cyclic normal-frame sources + minimum3/small explicit bases checked above. Then append every remaining factor one by one by ANY-D extension.
2. At least two factors ≥3 but none ≥4: nonbinary of width3 only. If ≥3 such factors use actual (3,3,3) base; otherwise exactly2 and at least one binary use (2,3,3). Then append rest.
3. At most one factor ≥3: at least two binary. Choose base (2,2,B) with B that nonbinary factor if present, otherwise B2. All B proved §§2–5 plus fixed B3 witness. Then append rest. 

These exhaustive alternatives give NormalFrame for every actual core of ≥3 factors by uniform induction; no dimension-by-dimension sweep. Separate 2-core frames hold A≥3,B≥4, but not universal (e.g. r<H for binary matrix core and 3×3); universal statement starts k=3. 

## 7. Universal near-unbalanced ordinary all ranks for order ≥4, exact marked threshold

Give any tensor of order n≥4 with dimensions d_1,...,d_{n−1},C (each ≥2). Define P=∏_{i<n} d_i, G=Σ_{i<n}(d_i−1), H=G+1, r=P−H. This core satisfies NormalFrame by §6. Consume the exact actual Gale proof from arbitrary-factor extension source §§6–7 (recalled below to make consequences explicit). 

For t ordinary marks and w genuine distinguished C-direction aux fibers with t+w=r, other aux all zero, actual radial quotient dimension Cr, each ordinary true projected tangent hyperplane G and every H conormal basis independent on generic common labels. Gale kernel basis of t actual last labels yields projected rank min(tG,CH), so exact affine rank min(PC,Cr+tG) for any C. Realization of any full-rank Gale matrix as true last-vector kernel, group disjoint labels into coordinate blocks each ≤H, proves rank, not arbitrary tangent additions.

For ordinary all secant/tangent ranks: if

    floor(rG/H) ≤ C ≤ r,

then for every positive owner count s, true generic affine tangent rank min(s(C+G),PC). Proof in arbitrary-factor extension §§7: at s=r expected always; C=floor(rG/H) nonperfect remove one actual owner (Gale relation projection zero on that owner means kernel zero using H labels per remaining K−1 coordinates, since r−1≥(K−1)H), after removing radial independent; upper r full. If C≥ceil(rG/H), add one actual pure core q outside each old projected hyperplane (pure spans and generic common open), all old U_i map onto W/<q>, old z span C (C≤r), so full at r+1 and r independent. Integer floor/ceil exact and perfect case; all other ranks via actual subset/addition. Projective secant dimensions obtained by affine minus one for positive rank. No new arbitrary rank assumption.

Thus all vector-dimension strings in this near-unbalanced interval on distinguished last factor, arbitrary factor count ≥4 and arbitrary smallest dimension ≥2, have complete ordinary expected-rank classification. This stays below usual unbalanced boundary C≥P−G=r+1; earlier AOP unbalanced rows separate. The remaining unrestricted balanced interval C<floor(rG/H), other marked axes/recursive mixed profiles, and whole AOP remain open. The construction is pure mathematical and can be Leanized later, but no Lean done here. Independent review should check actual dual chart, two-centers restriction iso, numerator functional nonvanishing, pure line section, and exhaustive base induction separately.
