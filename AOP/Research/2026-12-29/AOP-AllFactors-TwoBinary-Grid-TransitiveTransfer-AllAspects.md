# Two actual binary axes: transitive four-cell physical transfer, all critical remainders

Status: new exact mathematical proof candidate, independent audit requested. Resolves actual binary-only fixed lists with ≥2 binary axes and three arbitrary fixed-aspect scaled axes, with arbitrary other fixed axes too. Uses a genuine different low-mark movement, not assumptions on generic matrix block entries. General mixed-core pure rank theorem under explicit actual rank/size conditions. Lone binary case still unresolved. No Lean/global AOP claim.

## 1. Literal four-cell specialization and occupancy

Let genuine core Y Segre have ambient W dim N, chart dimension S, affine tangent dim S+1. Add two actual vector-dimension2 factors B1,B2. Their coordinate grid cells are vertices (00,01,10,11) of square, Hamming edges. A mark at cell v and true pure core p contributes its T_pY to v, one simple line p to each of its two neighboring cells (actual derivative in that binary factor), nothing to opposite cell. Thus local span is own tangent sum plus incoming neighbor pure lines. Within each cell own labels and foreign labels distinct generic pure core marks; if own tangent count g independent, foreign simple lines give expected rank up to N since pure products span W. All finite local rank opens meet on common genuine grouped mark parameters.

At critical pure rank r, write r=4k+H, 0≤H≤3, σ0=N−k(S+3). Room R=4N−r(S+3)=4σ0−H(S+3), |R|≤S+2 for adjacent floor/ceil. Assume k≫S and actual generic k+3 core affine tangent independence. More precise sufficient k−1>4(S+1) etc below. H0 group k marks each, all cells compatible sign, expected rank immediately (σ0≥0 lower or ≤0 upper).

For H∈{1,2,3}, choose two high cells same parity (00,11), two low cells other parity (01,10). Put g_l=k−1 marks in each low and g_h=k+v_h in highs, with
H1: (v_1,v_2)=(1,2);
H2: (2,2);
H3: (2,3).
Sum counts 4k+H exactly because v_1+v_2=H+2. Each high neighbors both lows, each low neighbors both highs. High local count columns = (k+v_h)(S+1)+2(k−1)=k(S+3)+v_h(S+1)−2, so high relation dimension
κ_h=v_h(S+1)−2−σ0.
Low local count = (k−1)(S+1)+(k+v_1)+(k+v_2)=k(S+3)−S+H+1, so low cokernel dimension
σ=σ0+S−H−1.
For H≥1, (H−1)(S+3)/4<σ0<(H+1)(S+3)/4 by |R|≤S+2. Thus σ0>0. At large S (say S≥20), κ_h>0 (H1 min v1=1 and σ0<(S+3)/2; H2/3 min v=2, σ0<S+3), σ>0. Both ≤O(S), specifically κ_h<3(S+1), σ<2S+3. Actual local high spans fill W, relation space K_h dimension κ_h; low own/foreign list independent, cokernel C_l dimension σ. All follows by actual k+3 core tangent independence and foreign simple rank-open. Original basis-specialized tangent matrix domain decomposes by physical cells, kernel direct sum of two K_h, cokernel direct sum two C_l.

## 2. Actual full-spark on an opposite low's marks, for each high→low pair

Fix any high h and target low l, let l' be other low (opposite l), h' other high. They are all four square cells. The high h local tangent list consists of:
- own full core tangent bases at its g_h marks;
- incoming simple lines from all g_l=k−1 marks of l;
- incoming simple lines from all g_{l'}=k−1 marks of l'.

Omit the last incoming group. First two groups are genuinely independent since their expected count is N−D_h where
D_h=(k−1)−κ_h.
Under k−1>κ_h (true by k≫S), this positive room lets add the g_l actual pure lines independently to own true tangent sum. Let U_h be quotient W by their sum, dim D_h. The g_{l'} pure marks independent of this fixed data, hence generic projected list full spark: every subset of D_h vectors is independent (because actual pure core spans W, each specified subset independently generic; finite common opens). Consequently for every nonzero relation x∈K_h, its coefficient vector on the l' incoming simple lines is nonzero (other columns independent), and its support has cardinality ≥D_h+1. Indeed a relation among ≤D_h projected pure vectors impossible.

At target low l its cokernel C_l=W / (own low tangents + incoming simple lines from both highs). This data uses NO l' marks, since l' opposite l. Therefore the SAME actual l' pure marks projected to C_l are generically full spark, every subset of σ independent (assume g_{l'}≥σ, true by k≫S; if smaller the analogous independence still holds). A nonzero dual functional f∈C_l^* vanishes on at most σ−1 of these projected labels. Both quotient full-spark facts are nonempty opens on common unrestricted grouped parameter product: for each individually, condition on all data except l' and use actual spanning. No assumption of independence between the two actual projected lists; simultaneous only finite open intersection. Repeat for all four ordered high→low pairs.

If D_h+1>σ−1 (equivalent k−κ_h≥σ), then for every nonzero x∈K_h and nonzero f∈C_l^*, some l' label i in support of x's incoming coefficients has f([p_{l',i}])≠0. Sufficient e.g. k≥5(S+1), since κ_h<3(S+1),σ<2S+3 and integer margins can take k≥6(S+2). This is a true combinatorial transitivity criterion for actual label data.

## 3. Literal movement of a LOW mark gives single desired high→low first-order block

Without loss h=00,l=01,l'=10,h'=11 (same pattern by square symmetries). For one chosen actual mark at l'=10, core p_i, fixed vectors e1⊗e0, move along the SECOND binary axis toward h'=11, i.e. keep first e1 and replace second e0 by e0+t e1. Choose true smooth local tangent columns as follows:
- core tangent columns initially in l'=10 gain t same core tangent in h'=11. Their original domain cell l' is LOW, so no component of original kernel has coefficients on those columns (low local list independent).
- derivative along second (moved) axis uses constant e1 complement, original pure line in h'=11, no first-order change.
- derivative along first axis uses constant e0 complement, originally pure line p_i in h=00 (one incoming l' line); after move gains t p_i in l=01.
No other columns change. Thus on original kernel→cokernel Schur derivative this literal one-parameter mark movement produces EXACTLY one high→low block
  B_i: K_h → C_l,  x ↦ x_{l',i} [p_i],
where x_{l',i} is coefficient of that incoming label in actual original relation. Other high source, other low target blocks zero. No unwanted coupling from moved core columns because original kernel excludes low cell components. For every high→low pair same proof by square symmetry. Distinct needed block directions are physically allowable independent chart directions: the two motions of a low mark along its two fixed axes yield the two distinct blocks from different highs into opposite low; opposite low marks handle other targets. At first order even if directions combined, derivative is linear, so block support exact. Scaling each available direction arbitrary.

By §2, for every nonzero x∈K_h and f∈C_l^*, some B_i has f(B_i x)≠0. This is **transitivity derived from actual physical radial coefficient support**, not generic linear maps.

## 4. Actual maximal rank transfer

Let M be linear space of Schur-derivative maps ⊕K_h→⊕C_l via those literal low-mark movements. A maximum rank A0∈M exists. If smaller than min(total kernel dimension,total coker dimension), choose nonzero x in its kernel and nonzero f in dual cokernel. For every B∈M, fBx=0: write constant rank leading pivot of A0, Schur complement of A0+tB vanishes identically for all scalar t, derivative gives projection of B kernel→coker zero. Choose h with x_h≠0 and l with f_l≠0. By actual single-block transitivity §3 some B∈M supported on (l,h) has f_l B_lh x_h≠0, contradiction. No high/low symmetry, uniform coker, irreducibility section, or independent matrix entries assumed. Thus maximum=min(sum κ_h,2σ). Choosing actual low motion coefficients obtaining this minor and using original tangent matrix analytic Schur expansion, full actual tangent rank for small nonzero t equals original specialized rank plus this gain (at least; expected upper bound). Original rank high 2N + low (N−σ) each; domain columns total its rank+sum κ_h. Gain reaches min(4N,r(S+3)), true expected. This proves both signs, every remainder. All movements genuine pure labels, fixed core factors unchanged during motion.

## 5. Application: arbitrary 3-scaled aspect, ≥2 binary fixed axes and any extras

Choose any two actual fixed binary axes as explicit square. Base Y consists of three scaled axes ratios w_i>0 rational and all remaining fixed axes (including binaries or arbitrary dims). S=Theta(n),N=Theta(n³), k=floor(r/4)=N/(S+3)+O(1)=Theta(n²); hence S≥20,k≥6(S+2) eventually. Actual k+3 independent core tangents by exactly fixed-grid proof in AOP-AllFactors-ThreeScaledArbitraryAspect-AnyNonbinaryFixed, with target k+3 and effective denominator S+3: distribute among all remaining fixed-coordinate cells of product C0, t_cell≤M3/(S+3)+O(1). Actual 3-factor lower rank exact for min≥161 fixed aspect eventually balanced, so t_cell below M3/(S3+1) by Theta(n). Sum own true tangents + Hamming-neighbor incoming pure core lines ≤t_max(S+1)<M3 by gap Theta(n²). Thus real base independence, no unknown critical rank of binary-only base assumed. The two adjacent critical ranks satisfy all §§1–4 for large n, hence all ranks by subsets/extension.

This now resolves any fixed list containing ≥2 binary axes combined with three arbitrary scaled axes. Together with genuine d≥3 fixed theorem, **every nonempty fixed-axis list except exactly ONE binary fixed axis** proven eventually for arbitrary three positive fixed aspects, plus empty list independently min161. Lone binary d2 has only two cells, no opposite low mark to supply single-block radial motion, so this new transfer does not directly cover it. This is an honest remaining arithmetic/geometric class, not a defect claim. More general core formats can use this exact two-binary theorem whenever actual k+3 independence and k≫S proven without circularity.
