# Complete aligned four-ordinary (3,3,C≥4) marked rank with C-direction auxiliaries

2027-01-01 JST. Completes t=4 aligned-frame marked classification for ALL auxiliary directions and counts (including prior w0 source). Actual full rank/conormal formulas, one bounded 28-pattern kernel for w1; no general AOP claim.

## 1. Statement

Vector format (3,3,C), C>=4, t=4 ordinary, u A-direction, v B-direction, w C-direction actual auxiliary fibers. Let F=C−4,a=u+v. For w>=1 put r=(5−w)_+. Then exact generic conormal dim:
- w=1: (4F−3a)_+;
- w>=2: (r F−min(3,r) a)_+.
Equivalently if w>=5 or F=0 full; w2 r3, w3 r2, w4 r1. For w=0 consume previous complete t4 exact source (C>=6 raw expected, C4/5 genuine exceptions). These formulas actual (may be below raw expected). 

## 2. Generic ordinary and C-aux reduction

Align four ordinary A,B generic projective frames x_i=y_i by independent GL as prior proofs, independent four z_i first4 C basis. Actual ordinary conormal = first4 slices skew scalar line (axis x_i), free F slices arbitrary R of dim5, matrices zero diagonal and sum of entries zero. A C-direction aux with actual x,y fixed imposes x^T H(z)y=0 for ALL z, separately scalar on every slice. On each nonzero ordinary skew line a generic pure test x,y is nonzero (nonzero bilinear matrix), so even first C aux kills all four ordinary slice variables, simultaneous nonempty open. On R, w generic pure matrix tests independent until dim5 (pure products span full matrix dual, restrict to subspace); thus free slices all same subspace R_w dim r. These rank conditions common nonempty opens, not assuming distinct aux tests per slice. After them conormal exactly R_w⊗C_free^* of dim rF. Each actual A/B aux contraction at chosen C z has rank <=min(3,r), so rank gain <=min(rF,min(3,r)a). If F=0 or r0 no residual.

## 3. w>=2 true full-evaluation capacity on free slices

If w=2 (r3), show nonempty actual chart where eval at generic y/x of R_w is injective rank3. Choose two pure C aux tests M12=0,M21=0 (indices1..3). Within R, remaining matrices
   [[0,0,p],[0,0,q],[r',s',0]], p+q+r'+s'=0.
For actual test y=(a0,b0,c0) contraction gives (p c0,q c0,r'a0+s'b0); c0!=0,a0!=b0 ⇒ injective (if p=q=0, s'=-r', difference nonzero kills). B contraction transpose symmetric. This proves nonempty eval-rank open in actual C aux/aux line parameters; ordinary scalar-kill open may not hold at this special witness, independently nonempty and intersects. 
If w=3 (r2), choose first two C aux with x=y and independent quadratic evaluations on symmetric dim2 component, killing symmetric, then third generic nonzero skew test leaves skew subspace dim2. Contraction of skew via cross-axis map at vector outside this 2D axis plane is injective on that subspace, either A/B type. Again actual eval-rank open nonempty and intersects generic scalar-kill open. 
If w=4 (r1), any generic test vector nonzero eval of nonzero matrix, injective; w>=5 zero. 
Thus for w>=2 choose aux labels at distinct free basis coords (up to F), actual contractions each rank r (<=3) on separately variable R_w coefficients. All common rank conditions nonempty opens (C aux parameters shared, test lines independently chosen). Such pure mark support gives exact increment min(rF, r a); if a>F append arbitrary. Meet generic upper. 

## 4. w=1 complete exact bounded kernel packing

R_1 has dimension4. An initial A/B aux supported at a free coordinate generically contributes rank3, leaves 1D there. Need pack three such scalar residual slices with one further label contributing rank3 (and analogous last f=1,2 rank f). Prove by bounded physical kernels for f∈{1,2,3} free coordinates: use SAME one C aux pure test x,y imposing scalar in each of f slices of original R (5 f dims); then f initial A/B aux each at distinct free basis coordinate; then one further A/B aux with actual C coefficient vector spanning those f. 
For each f, all 2^(f+1) ordered actual A/B direction patterns (4+8+16=28), stores actual integer x,y (common C aux), initial & final aux test factors, C coefficients. Exact finite-field rank certificate: first f C scalar rows +3f initial rows rank4f (full independent rows), adding final 3 rows gives full5f. Thus prior C scalar constraints independent; after them first f actual marks each rank3 and final mark contributes f. Every prefix correct; f3 final3. For f1 or2 last saturation rank1/2 respectively. Matrix reconstruction from literal R basis E_ij−E_21 (offdiagonal, last (2,1) 0-based), C auxiliary row x^T M y per slice, A/B contraction rows on C weights. Actual stored factors and exact mod1009 rank proof; no arbitrary matrix replacement. 
For arbitrary F free coords, group into triples and last f<=2. Choose one actual common C aux x,y satisfying ALL required block rank opens simultaneously: each finite kernel separately gives nonempty determinant/minor open in common C-aux + local block aux factors. Since shared parameter space is irreducible, finite intersection nonempty, also with all ordinary scalar-kill opens. No need identical fixed seed x,y simultaneously; seed proves nonempty open, not hard assignment. Block aux C-coordinate supports disjoint, and R_w reduction same true C aux. 
Order all initial F aux each at its own free coord rank3 (if fewer actual labels, use prefix), then one further aux per triple block rank3, then last f1/2 mark rank f if any. Each initial/last type arbitrary because all direction patterns included; assign actual given labels to prefix of full sequence, use arbitrary conceptual unused directions only to witness prefix, not impose extra marks. If a beyond saturation append. All actual marks supported in their block coordinates; constraints independent across blocks. Thus every prefix rank3 until saturation except possible final f, exact increment min(3a,4F). Meet generic upper. 

## 5. Scope

Together with previous exact w0 theorem this solves ALL auxiliary types/counts for marked t4 (3,3,C>=4), including genuine defects (formula vs raw count). C3,t4 already exact ordinary corank1 with any aux saturation by direct aligned proof SHA f615a093582324f04474c66c1c9e6ad0e9f354adee4cbb2f8435ffc92da17e33. Prior w0 complete source SHA aa6381c82baf8de7ae333c0f8d8095bb1da61cd6decb57cb5f70bf9e0c06b3ef, ordinary sym/skew source efdef1b46ca59ff8cb11adfef3c250bd92bb81d0defd2bc3fe2f059b3cc8bb99. New w1 exact fixed direction kernels all stored and independently reconstructed; w>=2 actual symbolic proof. No other t or non-equal core theorem, no arbitrary marked/AOP closure, no H3/Lean. Independent audit requested.

