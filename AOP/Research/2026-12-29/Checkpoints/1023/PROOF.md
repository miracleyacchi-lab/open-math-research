# Ordinary upper adjacent for odd A and odd B via genuine overcomplete mixed triple group and old-kernel transfer

Paper mathematics extending actual old-perfect pair/triple techniques. Base sources:
ordinary all-minimum upper commutator surj SHA 4ab75f5cc3d23b4d56b96772cd58953165bbeadd280008b5c283fd57658698d8;
even-A odd-B triple group SHA e7b9df93c9c77583bc7f1a9f827c1d9822256e09c114aa8c76bb69e60976f335;
odd tight 5-block pole lemma SHA 253e86818d0055501531c9af700c388cf97f47344158a00f23ffa7bf045e4662;
lone source separation coordinate-limit pair lemma SHA 257e6a7b28553cf88ab785bc6bb060d7a58d6217634fb334f7f46d84cdd18688.
New feature: old C0 tuple is OVERcomplete (not invertible), we use a genuine graph-adapted right inverse and its actual existing source-kernel vectors. Their images fill the otherwise missing binary quotient at A=4q+1, and big triple sub-slab W4. No lower theorem; actual scoped obstruction in §8. All statements paper-level, pending independent review of this source and bases, not Lean or general AOP.

## 1. Theorem / exact arithmetic scope

A=2k+1 odd≥5, B=2m+3 odd, C0=A+B−2, C=C0+1=A+B−1. Write N=floor(m/2), l=m mod2, j=floor((A+1)/4)≥1, old r_old=(AB+1)/2, s=A−2, q0=A−2j. Assume m≥j and

    N ≥ 4 + (k−2) + l ceil(q0/min(j,2)).

Then ordinary actual generic tangent span at r_old+j fills ambient A B C. Under exact strict guard

    2AB > (2j−1)(4B+4A−6),

r_old+j is the TRUE upper critical rank. Indeed AB C/(2C0+1)=r_old−1/2+AB/(4B+4A−6), and this lies >r_old+j−1 by guard, <r_old+j because A/4−1/2<j. (A=4q+1 gives j=q; A=4q+3 gives j=q+1.) Larger ranks fill by monotonicity. This gives odd A/B sufficiently large on the same C=A+B−1 boundary. Other aspect offsets and lower adjacent rank of odd A/B not claimed.

All spaces over C; exact constant-size GF local witnesses below imply corresponding nonempty characteristic-zero rank opens by nonzero integral/rational minors. They are not random evidence substituted for a proof. All growing large-rank steps analytic.

## 2. Genuine 3×3 five-pure local seed, exact tests and open status

We require from 5 actual pure rank-one x_i⊗y_i in real 3×3 factors a rank5 pure span S_b, W_b=(C^3⊗C^3)/S_b dim4. The following elementary local rank conditions are nonempty opens:
1. each own projected matrix tangent fills W_b (rank4);
2. for an actual basis x'_1,x'_2,x'_3 of first factor, each x'_i⊗C^3 image is a true 3-dimensional hyperplane U_i in W_b, their three normals independent, hence U_1∩U_2∩U_3 line. For actual distinct v_i=(1,d_i) in a binary last subspace, sum v_i⊗U_i→C^2⊗W_b has rank8 (kernel line), because the sole relation among three v_i makes every relation use scalar multiples of one common vector in these three hyperplanes. The weighted map with d_i² on this relation gives a nonzero scalar times that vector (Vandermonde). Moreover FOUR independently chosen such actual bases can have their four intersection lines span W_b. Same assertions with factors transposed.
3. for five actual A-lines x_i of those pure labels, regular semisimple diagonal D, actual five v_i∈C^3, the block from planes span{x_i,D x_i} (dim2) into C^3⊗C^3 via v_i has rank9 (kernel line), and freely chosen scalar weights λ_i give nonzero weighted output on that kernel. Same with their y_i. This models an actual triple-group surplus block, not arbitrary coefficient matrices.

For item3, an analytical surjectivity witness: choose first three x-lines supported respectively on coord pairs (2,3),(1,3),(1,2) with both coefficients nonzero, v_i the three coordinate vectors. Their planes span corresponding coordinate planes, missing one direction per private slot. Two further owner planes supported (1,2) and (1,3), with v4=(1,1,0) supplying both first two missing coordinates and v5=(0,0,1) third. Generic perturb preserves. Kernel nonzero sees some nonzero owner component, choose λ at that component, so nonzero weighted-output open. Item2 hyperplane intersection derived exactly from true row-plane dimensions; its nonempty line-spanning rank condition, and all item1 ranks, verified jointly by the explicit fixed local GF1009 script below. This constructs actual five pure labels, quotient via actual basis pivot, actual row and col fibers, verifies rank3 each, rank8 each actual binary block, and four lines independent. It also directly verifies both item3 rank9/weighted-output on the SAME 5 pure labels. All output uses fixed integer seed; reduce nonzero pivots in mod1009 implies nonzero corresponding integer determinants/lifted rational minors over C (quotient/kernel charts use nonzero pivot denominators). Thus the rank-open assertions actually nonempty in the irreducible pure product domain; row/col versions compatible also by that witness or finite-open intersection.

We may fix a generic such 5-pure local core for all later uses: all above are finite nonempty opens, projections on generic choice of core have nonempty fiber opens in free basis/v-weights variables. To see this directly rank conditions polynomial/rational on full product, expand a nonzero witnessing minor in free variables; not all coefficients identically zero on core product. Thus choose core in their common nonzero coefficient opens, then permitted auxiliary choices exist. No unsupported universal generic hyperplane claim.

## 3. Actual old overcomplete mixed binary / triple configuration

B split m binary groups plus one triple group B_T. Pair 2N binary groups leaving l lone. Each binary g has A old ordinary labels with A-factor eigenbasis of D_g regular semisimple, eigenvalues d_{g,i}, B=(1,d_i) in group; actual old quotient W_g≅V=A-space as earlier.

Inside triple group split actual A-space into k−1 binary slabs V_a and one A3 slab V_b. In each binary slab, three old labels with distinct A-lines, actual y basis of B_T. In big slab V_b, use five actual pure marks of §2, A and B coordinates in V_b,B_T. This gives triple owner count 3(k−1)+5=3k+2=(3A+1)/2. Old total r_old=mA+3k+2. Pure S0 direct by B groups and A triple slabs, dim r_old; old W0 quotient dimension AB−r_old=r_old−1, actual W_T=⊕_{binary slabs} W_a dim3 each plus W_b dim4, total3k+1=(3A−1)/2.

True old projected core tangent U_i:
- binary group owner: own full W_g, 2-plane in every other binary g, actual x_i⊗B_T image dim3 (nonempty open: choose x_i supported binary slab outside old lines, or use row fiber hyperplane in V_b). Total A+2(m−1)+3=C0.
- triple owner from binary slab: full own W_a3, 2-planes in other binary slabs (old y basis generic all coordinates nonzero), A3 external A-arm image V_b⊗y dim3 by generic col-fiber rank open of §2. Triple internal total3+2(k−2)+3=A+1. 
- triple owner from big A3 slab: own full W_b4 by §2, 2-planes in each other binary slab from y components generic nonzero, total4+2(k−1)=A+1.
- all triple owners additionally external binary planes span{x_i,D_g x_i} dim2 each. Total A+1+2m=C0. Planes true dimension on generic no-common-line open. All subspaces direct by actual group/arm decomposition. In particular even though J will be surj, its raw domain owner dimensions exact. 

Last C0-space S⊕⊕ V_g⊕V_T exactly as prior odd-B even-A: dim S=A−2, binary V_g2, triple V_T3. Binary last labels Vandermonde z form own Z_g=S⊕V_g; triple actual z free in Z_T=S⊕V_T dim A+1, projections v_{a,i} basis of V_T per binary A slab, big A3 slab old5 projections arbitrary generic. Let J map true ⊕ U_i→C0⊗W0 by Σ z_i⊗u_i. Actual J is SURJECTIVE, kernel dim C0, under simultaneous rank opens proved via block decomposition below. It is NOT injective; no subsequent step treats it as iso.

In each binary W_g:
- own labels iso to Z_g⊗V,
- external binary V_h⊗V square commutator block iso as prior when commutators invertible,
- external triple block into V_T⊗V has source dimension (3k+2)*2=3A+1, target3A. Surjectivity witness D_g block diagonal across actual A slabs. In each binary slab, 3 v_i basis and each owner plane full slab2, gives iso. Big A3 slab five x_i planes with v_i∈V_T yield rank9 by §2 independent local seed, surplus1. Thus external triple block has actual kernel dimension1. Choose scalar weights to give nonzero weighted output from this kernel in big A3 slab (on the witness this is exactly §2 item3). This weighted nonzero rank condition remains nonempty open, used later for A4q+1 binary target remainder. Both primary and secondary D_g allowed: secondary approaches any prescribed regular semisimple primary spectrum and basis for small γ, retaining all these rank opens. 

In W_T:
- own triple group map J_TT onto Z_T⊗W_T surjective, surplus A+1. Witness internal triple geometry: view its k−1 binary A slabs as binary groups, preserved B_T of dimension3, and one big A3 triple slab (5 labels). Local last Z_T dimension A+1=(1)+2(k−1)+3; common1 plus binary private2 and big slab private3. Each binary group's 3 labels (1,d_i) with y eigenbasis of actual 3×3 matrices and local Vandermonde last give own full W_a; external binary blocks same generic commutator iso. Big group owns full W_b by §2; its 5 actual local z labels spanning 4-dimensional own last span give surj onto that own subspace tensor W_b. External 5 big labels into a binary group: true planes span{y_i,D_a y_i}, 3-private block rank9 from transposed §2 item3. External 3 binary labels into big group: actual col fibers V_b⊗y_i hyperplanes, rank8 via §2 item2. Thus each projected block surj, whole internal J_TT surj. These witnessed internal conditions are nonempty opens on product of true triple core labels and last labels z∈Z_T (here last decomposition only test witness); intersect arbitrary global private projections and weighted constraints ℓ(s_i) as later since last z_i still genuinely free.
- each external binary h into V_h⊗W_T has source3A (A owner B-arm fibers each dim3) and target2 dim W_T=3A−1. Surj witness choose binary eigenbasis aligned A slabs, two per small slab and three in big. Small slab each x_i⊗B_T full W_a, their two private binary z dirs independent. Big slab three actual row fibers hyperplanes from §2 item2, true rank8/kernel1. Thus external binary block has kernel1. Moreover for four independent binary groups primary choices align big slab x bases to four §2 bases so these base-kernel intersection vectors jointly span W_b. This yields a nonempty rank test used in §5, not a blanket claim for arbitrary fixed x-basis. E-slabs and col/row local witness-compatible via generic common pure S_b.

All assertions external triple-related block SURJECTIVE already at binary paired ε=0 are nonempty opens on common product of actual pair matrices (independent primary spectra/GL, small γ partner, etc), true triple core labels and z in Z_T. For any secondary, take partner small γ near a valid regular primary, rank persists; off-pair binary commutators require invertible as prior. Generic pair/source pole coker and subspace conditions separately witnessed below. Finite nonempty opens intersect. At actual small nonzero ε each paired commutator invertible, all other blocks surj. Hence global J surj, domain r_old C0, target (r_old−1)C0, exact kernel C0. Direct group structure assures localized kernel vectors below: choose external block relation supported in one W_g or W_T, cancel its S part within that target's own J; all corresponding owner components inside actual U_i by group-direct sum. Their other W components zero.

## 4. Actual inverse-weighted source maps with overcomplete J (no fake inverse)

Use scalar λ_i=alpha_group ℓ(s_i), ℓ first common S coordinate. For binary α=0/1 paired opposite, triple α_T=2, possible lone binary α=0. Triple last marks genuinely arbitrary in Z_T, choose λ accordingly; their S values free for weighted-output nonempty condition. For any own-group tensor in Z_g⊗W_g or Z_T⊗W_T, choose preimage via that group's surjective own map. Weighted output EXACTLY (alpha_g ℓ⊗id)(that tensor) independently of choice, because weights are evaluations of the actual last labels by this same functional; own-kernel weighted output zero.

For source C0⊗W0 choose a right inverse R of actual J respecting the decomposition by target W_g, and within each target choose own right inverse on own Z_g tensor; external quotient blocks separately use true right inverses and cancel S pieces via own map. For paired binary blocks true iso, so their private V→F=Σ λ_i R_i transfer exactly earlier commutator formula, no freedom. For triple-related surj blocks arbitrary actual right inverse available, finite at ε=0 (can choose fixed pivot). Own compensation still subtracts alpha_receiver ℓ(s_i), even when own map surjective noninjective. F_R is a chosen actual physical preimage transfer, and we additionally use weighted images of J kernel explicitly. Nothing depends on treating R as inverse on old raw domain.

Add j genuine new ordinary marks x_j independent, y_j with binary components (0,t_gj) and triple t_Tj e3 (e3 generic, not in any pair y-span in binary slabs), initially last e_new. Require all t entries nonzero and binary-mat column rank j (ample m). New projected pure q_j independent via binary group components; P=span q_j. Shared actual radial C⊗(S0+new pure span) fixed. Because J surj, old C0-side reduced map onto C0⊗(W0/P) surj with genuine source relations both J kernel and R(C0⊗P). We only need actual transfer DESPITE possible redundancies: each old U_i is a projection of literal old tangent columns, can lift chosen actual vector back to raw columns; terms in enlarged shared radial then vanish as permitted, source relations legitimate. True new e_new target T contains every local B-arm L_g=X+D_gX or L_T=projected X⊗B_T, X span x_j, P inside these. Need full W0 modulo T, enough modulo all local L. No lower radial/individual new independence required.

## 5. Paired binary target surjection: old base kernel fills the exact missing one if A=1 mod4

If A=4a+3, j=a+1, use prior all-min upper blocks a size4 plus one size3: actual leading pole of private paired V_h⊗P surj onto V/L_g separately in each target group, as previously (with current t_gj nonzero). Offpair blocks finite at ε0, no leading triple/lone contribution. Actual old J kernel available extra but not needed in these binary quotients.

If A=4a+1, j=a, use previous tight odd 5-block lemma (one size5 nullity2, others size4 nullity2, total A=4j+1). Pair lead E_g dim2j, disjoint L_g dim2j, so covers H_g=L_g+E_g dimension A−1. Need one missing actual quot row per paired target. The old external triple→binary kernel described in §3 provides it. At chosen binary target g its true external block has kernel line. Cancel residual S component by actual own-group right inverse, giving a vector in actual old J kernel, supported in W_g only. Its weighted output is (alpha_T−alpha_g) times external ℓ(s_i)-weighted sum. At test block-diagonal D_g this w lies in big A3 slab, nonzero by §2 rank9 weighted test, and scalar α_T−α_g nonzero BOTH directions (triple alpha2 deliberately). Show admissible paired H_g,H_partner can avoid this w simultaneously at ε0: choose primary D_g regular diagonal on A slabs at nonzero witness, with generic X linar independent such w outside X+D_g X. Nonemptiness since X can be supported on 2j coordinate pairs avoiding one nonzero coordinate of w; then generic all needed 2j row restrictions of [X,D_gX] full, rank-open intersection. Choose 2j coordinate classes independent and avoiding w mod L (quotient dim2j+1), use prior lone-source separation coordinate-limit construction for actual odd tight 5block: h−1 4blocks output coordinate dominance, 5block U row killing k,Tk, other not and V large selected dominant, source coker unselected coordinates, full row minors give pair coker input rank. This makes actual leading E_g approach that coordinate space, hence w outside H_g. Choose partner sufficiently near primary via γ small: its actual external triple block kernel and weighted output continuous (rank9 stable, regular kernel chart), so w_partner tends to same nonzero line up to scalar; its L and E near same limiting spaces. Both H avoid. All these are nonempty rank opens on same pair+triple+X product, can require for each pair independently (shared generic triple data and X). Consequently each binary target's paired private pole images E_g plus actual old base-kernel output w_g span quotient modulo L_g. At ε→0 scale private source by ε, leave these true localized kernel outputs unscaled; combined full. Localized kernel vectors depend regularly on ε already at zero (triple block/own binary surj pivots), not involving singular paired inverse. This is the extra one needed, not a claim 2j pole dimensions fill 2j+1 quotient alone.

## 6. Fill triple target W_b by actual old kernels, remaining rows by actual shared tilt; optional lone binary

Select four dedicated binary primary probe groups (one per distinct pair), eigenbasis test aligned A slabs, with the three basis vectors in big A3 chosen among the four exact §2 row-fiber hyperplane intersection choices. The external binary→triple block's actual kernel1 at this witness localized in W_b (small slabs iso). If v_i=(1,d_i) with distinct d in big slab, its relation is unique v dependence multiplying common hyperplane vector in W_b. Effective scalar weights after canceling S part using own triple surj equal (alpha_h−alpha_T)d_i², thus NONZERO by 3-value Vandermonde, so weighted old K output the same true line in W_b. Four such choices span W_b exactly at witness. At generic common data actual lines may spill other triple slabs; we do not assume they stay in W_b. Instead verify combined triple target rank from these kernel outputs and following shared-tilt probes on this witness, hence a joint rank-open in actual data. Each kernel vector chosen regular via external quotient surj (true one-dimensional kernel) and own triple compensation chart, localized in W_T (even if not W_b after generic intersection). At any data all nonzero scalar factors α_h−α_T, and weights own compensation precise via interpolation. No invented independent source vectors.

Small triple slabs a: R_a=image V_a⊗e3 dim2, W_a/R_a dim1 and nondegenerate 2×2 functional modulo e3 as odd-B base (three distinct x and three distinct y/e3 lines). With j new x vectors, projected B-arm matrix onto direct sum of these k−1 one-dimensional quotients has row rank k−1 generically because 2j≥k−1 and per slab each bilinear row evaluation freely variable via x_{j,a}. Thus L_T+W_b+Σ R_a=W_T. If j≥2 each R_a spanned by row new q_j components generically x_{j,a} span V_a. Global q_j,T in L_T (may include W_b part already filled), so ANY one small slab row can be omitted, others plus L_T+W_b suffice. Use k−2 dedicated probe groups alpha1, one per remaining small row a, test actual binary primary eigenbasis two vectors per small A slab avoiding triple lines, three basis in big with true hyperplane rank8. Inside small a actual ext two 3-fibers each fill W_a; v-direction inverse-weighted F_R on source q_T multiplies its row by (alpha_p−alpha_T)(d1+d2), exactly interpolation as prior; choose pair eigenvalues sum1 in target row,0 other small rows, all globally distinct. Contributions on big W_b arbitrary (already filled at witness). Thus each of these actual probe maps from P spans R_a modulo big W_b and L_T in desired only row among small. If A5, k=2,j=1, only one small slab, no such probes: x_{1,a}⊗B_T already full W_a3 generically (old triple x line distinct), so actual L_T projected to small row full; W_b plus it covers W_T. The dedicated four base kernel images sufficient. This verifies all A odd≥5.

If optional lone binary target g0 alpha0, dimension q0=A−2j of V/L_g0; choose quotient basis from eigenbasis coords of freely regular semisimple D_g0 with X generic row restrictions. Partition those coords into sets of size ≤min(j,2). For each set choose separate dedicated alpha1 primary probe binary group; v-direction transfer into lone by previous arbitrary diagonal limit with odd-cycle permutation (A odd, one A-cycle) yields projection onto that coordinate set. Since X row ranks generic, it covers entire chosen quotient directions using source P. Need ceil(q0/min(j,2)) such probes. This nonempty rank test is actual free D_g0+probe primary parameters, intersect other paired/triple opens.

Use DISTINCT S basis coordinates for triple row probes and optional lone probes, total (k−2)+l ceil(q0/min(j,2)) ≤ s=A−2 (for A5 case0+3≤3, others obvious). Four kernel probe pairs plus these fit N explicit guard. At common zero-limit data, all the joint aforementioned conditions are nonempty algebraic opens in the same actual pair+triple+X product: combined triple rank is witnessed with dedicated groups aligned in slabs using §2 values and row probe controls, without assuming arbitrary other paired rank in that witness; separately paired/extra kernel rank, lone rank, all triple blocks surj at zero, and off-pair inverse ranks each nonempty and hence common. The joint desired triple rank test includes actual new L_T, four actual J-kernel weighted outputs chosen using regular own compensation, and the chosen shared probe maps from P. Its witness spans W_b and omitted-row complement as just proved; at final common data may spill but augmented rank remains full. No spatial support claim transported unjustified.

## 7. One actual tuple, right-inverse adaptation under tilt, genuine final movement

Fix this common zero-limit actual choice; choose paired block perturbations ε simple poles. For nonzero ε J surj. At tau=0 choose regular right inverse per target as §4 (external block solve then compensate S); choose actual localized old base-kernel vectors with continuous ε dependence for triple→binary binary missing directions and four binary→triple triple-kernel probes (their external blocks surj already at zero). Begin actual tilts ONLY of triple group's own Z_T and optional lone binary Z_0: Htilt_g:S→sum dedicated probe private V from respective allocated S coordinates, zero on own V_T/V_0, transform each actual z_i by z_i+tau Htilt(s_i). All other labels fixed. J(tau) stays surj at fixed ε near zero. Own map onto tilted own Z_g(tau) remains surj by invertible graph transform of own last marks. A regular right inverse R_g(tau) respecting own-span first exists: choose actual pivot for own map, choose complementary last basis, solve quotient external map via nonzero pivot near tau0, compensate own components. Can choose extension agreeing with specified tau0 right inverse on each quotient complement (any alternative differs by kernel and can be regular-adjusted), and own weighting scalar independent of preimage. Hence for any q∈P with q_g∈L_g, weighted transfer F_R on own span always scalar q_g; exact same tilt identity

    F_R,g(tau)(s⊗q)=−tau F_R,g(tau)(Htilt_g(s)⊗q) modulo L_g

for tilted groups, and un-tilted groups zero modulo L_g. For each chosen actual old kernel vector k0 at tau0, extend regularly k(tau)=k0−R(tau) J(tau)k0, which remains exact kernel and agrees at zero. This tracks actual base-kernel vectors (not assuming they stay localized after tilt). Their weighted output continuous in tau.

At tau=0, consider:
* ε-scaled paired private source R(V_g⊗P) weighted F columns lead E_g in paired target groups and zero elsewhere; for A4q+1 append finite localized binary target old J-kernel directions w_g, yielding full V/L_g in each binary paired group.
* Four finite old J-kernel probe outputs into triple W_T, together with derivatives of shared S⊗P columns at tau=0 for allocated triple tilts, span W_T modulo L_T via joint rank test §6. Other group contributions of these derivative columns zero modulo local L (same S in own span), and base kernel outputs at zero truly localized W_T.
* If lone binary, its dedicated other shared S derivative columns span its quotient by separate allocated S coordinates. Triple/lone derivative no mutual spill because Htilt supported disjoint S directions, exact identity.

Thus combined augmented full row rank in W0 at ε limiting data after appending actual local B-arm columns (in each W_g and triple). Paired columns scaled ε, triple and binary base kernel columns finite, shared derivative finite from offpair probe values. Choose sufficiently small nonzero ε with augmented rank intact and J surj. Then take sufficiently small nonzero tau: paired source columns continuous, actual kernel continuations continuous, shared columns scaled tau^-1 converge modulo fixed local L to exact derivatives. Rank persists. All these actual sources lie in old C0-side kernel after quotient by P: either genuine J kernel or right-inverse of C0⊗P. 

Finally move old last vectors by actual σ λ_i e_new (σ≠0), new last marks e_new fixed. Shared full radial C⊗(S0+new pure span) unchanged. Old C0 block onto C0⊗(W0/P); actual source kernel e_new output σ weighted old transfer. By combined rank above it fills W0/P modulo new actual B arms (thus also modulo whole new tangent T/P). Consequently original full ambient filled by triangular operation (select old component then adjust e_new via true source kernel plus actual B arms). No need any new cross relation injection, and no claim old domain independent. This is exact upper surjectivity on one actual factor tuple. 

## 8. Remaining lower odd/odd obstruction scoped to THIS old overcomplete triple layout

This upper approach cannot simply be reused as a last-only injective lower proof for odd A/B. In old overcomplete core layout, W_T dimension3k+1. Actual projected old core domain components contributing to W_T have total r_T(A+1)+m 3A, with r_T=3k+2, while old last C0×W_T dimension (A+1+2m)(3k+1). Difference is exactly A+1+m. Thus whenever J on this actual W_T surjective (as in our upper), its localized source kernel there has dimension A+1+m, and EVERY weight-only old last movement maps those actual core components back into W_T, of dimension3k+1. For m large (A+1+m>3k+1) such localized kernel cannot inject under last-only transfer even after any last-span tilts retaining old core group decomposition, regardless of new radial removal. This is strictly an obstruction to this particular old overcomplete core and last-only route, not a tensor defect or lower failure of general configurations. Lower requires genuine core factor exchange / different grouping, still open here. Scope no lower conclusion.

## 9. Exact constant-size local seed and actual finite odd/odd upper sample

First script exact GF1009 local five-pure 3×3 core rank5, all own projected tangent4; actual row and col external basis fiber planes rank3, local binary block rank8/one common-line kernel, four independent actual common lines span W4 (both row/col), five-line private3 rank9/one kernel and nonzero weighted output. This is the finite nonzero-minor witness of §2, enough to lift generic condition to characteristic zero (no probabilistic assumption). Second script actual full small mixed old overcomplete configuration A5,B9,C13, old J target264 full (kernel C0=12), actual new core T13 plus true source transfer fills W0 dim22, true upper ceil24 ambient585/raw600. This finite actual sample below conservative pair-count theorem guard; no inference infinite theorem from a single sample.

```python
import numpy as np
P=1009
rng=np.random.default_rng(240108)
def rr(M):
    X=np.array(M,dtype=np.int64,copy=True)%P;n,m=X.shape;piv=[];j=0
    for k in range(m):
        ids=np.flatnonzero(X[j:,k])
        if not len(ids): continue
        i=j+int(ids[0]);X[[i,j]]=X[[j,i]]
        X[j]=X[j]*pow(int(X[j,k]),-1,P)%P
        f=X[:,k].copy();f[j]=0
        X=(X-f[:,None]*X[j][None,:])%P
        piv.append(k);j+=1
        if j==n:break
    return X,piv
def inv(M):
    n=len(M);X,p=rr(np.concatenate([M,np.eye(n,dtype=np.int64)],axis=1))
    assert p[:n]==list(range(n))
    return X[:,n:]
def null(M):
    X,p=rr(M);n=M.shape[1];free=[j for j in range(n) if j not in p];N=np.zeros((n,len(free)),dtype=np.int64)
    for k,j in enumerate(free):
        N[j,k]=1
        for i,r in enumerate(p):N[r,k]=-X[i,j]%P
    assert np.all(np.array(M)@N%P==0)
    return N
xs=rng.integers(1,P,(5,3));ys=rng.integers(1,P,(5,3));I=np.eye(3,dtype=np.int64)
rad=np.array([np.kron(x,y) for x,y in zip(xs,ys)],dtype=np.int64).T%P
J0=np.column_stack([rad,np.eye(9,dtype=np.int64)]);_,p=rr(J0);assert p[:5]==list(range(5));Q=inv(J0[:,p])[5:]
for x,y in zip(xs,ys):
    raw=Q@np.column_stack([np.kron(x,b) for b in I]+[np.kron(a,y) for a in I])%P
    assert len(rr(raw)[1])==4
print("five true S radials rank5, each own quotient tangent rank4")
for transpose in (False,True):
    lines=[]
    for test in range(4):
        X=rng.integers(1,P,(3,3));inv(X)
        normals=[];planes=[]
        for i in range(3):
            U=Q@np.array([np.kron(y,X[:,i]) if transpose else np.kron(X[:,i],y) for y in I],dtype=np.int64).T%P
            assert len(rr(U)[1])==3
            normals.append(null(U.T)[:,0]);planes.append(U)
        line=null(np.array(normals))
        assert line.shape==(4,1)
        # exact actual V_h binary 3 marks, one dependence; maps of hyperplanes surj2*4.
        vs=np.array([[1,1],[1,2],[1,3]],dtype=np.int64)
        J=np.column_stack([np.kron(v,u) for v,U in zip(vs,planes) for u in U.T])%P
        assert len(rr(J)[1])==8
        lines.append(line[:,0])
    L=np.array(lines).T
    assert len(rr(L)[1])==4
    print("col" if transpose else "row","fiber 3-by-3 basis, each true block rank8, actual four intersection lines span W4",L.tolist())
    # 5 external labels in a genuine 3d target; each actual plane x,Dx (or y,Dy), v private3.
    qs=ys if transpose else xs
    D=np.diag([1,2,3]);vs=rng.integers(1,P,(5,3))
    J=[];W=[]
    weights=rng.integers(1,P,5)
    for q,v,lam in zip(qs,vs,weights):
        plane=[q,D@q%P]
        assert len(rr(np.array(plane).T)[1])==2
        for u in plane:J.append(np.kron(v,u));W.append(lam*u%P)
    J=np.array(J,dtype=np.int64).T%P;W=np.array(W,dtype=np.int64).T
    N=null(J);assert N.shape==(10,1)
    w=W@N%P;assert np.any(w)
    print("3-private transfer true rank9/kernel1 weighted output",list(map(int,w.flatten())))
print("PASS exact local actual 3x3 five-pure geometry")
```

Actual exit code0:

```
five true S radials rank5, each own quotient tangent rank4
row fiber 3-by-3 basis, each true block rank8, actual four intersection lines span W4 [[624, 671, 974, 121], [872, 46, 462, 564], [943, 623, 486, 545], [1, 1, 1, 1]]
3-private transfer true rank9/kernel1 weighted output [524, 860, 567]
col fiber 3-by-3 basis, each true block rank8, actual four intersection lines span W4 [[575, 999, 468, 402], [7, 988, 556, 997], [786, 142, 919, 88], [1, 1, 1, 1]]
3-private transfer true rank9/kernel1 weighted output [183, 197, 799]
PASS exact local actual 3x3 five-pure geometry
```

```python
import numpy as np
P=1009
rng=np.random.default_rng(240109)
def rr(M):
    X=np.array(M,dtype=np.int64,copy=True)%P;n,m=X.shape;piv=[];j=0
    for k in range(m):
        ids=np.flatnonzero(X[j:,k])
        if not len(ids): continue
        i=j+int(ids[0]);X[[i,j]]=X[[j,i]]
        X[j]=X[j]*pow(int(X[j,k]),-1,P)%P
        f=X[:,k].copy();f[j]=0
        X=(X-f[:,None]*X[j][None,:])%P
        piv.append(k);j+=1
        if j==n:break
    return X,piv
def inv(M):
    n=len(M);Z,p=rr(np.concatenate([M,np.eye(n,dtype=np.int64)],axis=1))
    assert p[:n]==list(range(n))
    return Z[:,n:]
def check(A,B,h,upper):
    k=A//2;m=(B-3)//2;C0=A+B-2;S=A-2; r0=(A*B+1)//2; M=A*B; Wdim=M-r0
    I=np.eye(C0,dtype=np.int64);IA=np.eye(A,dtype=np.int64);IB=np.eye(B,dtype=np.int64)
    olds=[];tilt={}
    for g in range(m+1):
        if (upper and (g==m or (m%2 and g==m-1))) or (not upper and g<m-(m%2)):
            L=rng.integers(0,P,(C0,S));L[:S]=0
            L[S+2*g:S+2*g+(3 if g==m else 2)]=0;tilt[g]=L
    for g in range(m):
        X=rng.integers(0,P,(A,A));inv(X)
        eig=rng.choice(np.arange(1,P),A,replace=False)
        alpha=g%2
        if g==m-1 and m%2:alpha=0 if upper else 1
        for i,t in enumerate(eig):
            t=int(t);x=X[:,i];y=np.zeros(B,dtype=np.int64);y[2*g:2*g+2]=[1,t]
            sv=np.array([pow(t,j,P) for j in range(2,A)],dtype=np.int64)
            z=np.zeros(C0,dtype=np.int64);z[:S]=sv;z[S+2*g:S+2*g+2]=[1,t]
            if g in tilt:z=(z+tilt[g]@sv)%P
            olds.append((x,y,z,alpha*pow(t,2,P)))
    # Triple group: 3 basis y labels with distinct x-lines in each A-slab.
    for a in range(k):
        count=3 if a<k-1 else 5
        Y=rng.integers(1,P,(count,3));V=rng.integers(1,P,(count,3))
        eig=rng.choice(np.arange(1,P),count,replace=False)
        for i,t in enumerate(eig):
            x=np.zeros(A,dtype=np.int64)
            if a<k-1:x[2*a:2*a+2]=[1,int(t)]
            else:x[-3:]=rng.integers(1,P,3)
            y=np.zeros(B,dtype=np.int64);y[-3:]=Y[i]
            sv=rng.integers(0,P,S)
            z=np.zeros(C0,dtype=np.int64);z[:S]=sv;z[-3:]=V[i]
            if m in tilt:z=(z+tilt[m]@sv)%P
            olds.append((x,y,z,2*int(sv[0])%P))
    assert len(olds)==r0
    rad=np.array([np.kron(x,y) for x,y,z,lam in olds],dtype=np.int64).T%P
    raw=np.concatenate([rad,np.eye(M,dtype=np.int64)],axis=1)
    _,p=rr(raw);assert p[:r0]==list(range(r0))
    Q=inv(raw[:,p])[r0:,:]
    def U(x,y):
        return Q@np.column_stack([np.kron(a,y) for a in IA]+[np.kron(x,b) for b in IB])%P
    J=[];weight=[]
    for x,y,z,lam in olds:
        raw=U(x,y);_,p=rr(raw);assert len(p)==C0
        for u in raw[:,p].T:
            J.append(np.kron(z,u)%P);weight.append(lam*u%P)
    J=np.array(J,dtype=np.int64).T;weight=np.array(weight,dtype=np.int64).T
    X=rng.integers(0,P,(A,h));tc=rng.integers(1,P,(m+1,h));e3=np.array([0,0,1],dtype=np.int64)
    Y=np.zeros((B,h),dtype=np.int64)
    for g in range(m):Y[2*g+1]=tc[g]
    Y[-3:]=e3[:,None]*tc[m]
    pure=[Q@np.kron(X[:,j],Y[:,j])%P for j in range(h)]
    trueT=np.concatenate([U(X[:,j],Y[:,j]) for j in range(h)],axis=1)
    rhs=[np.kron(z,q)%P for q in pure for z in I]
    if not upper:
        for j in range(h):
            for l in range(h):
                if j!=l:rhs.append(np.kron((j-l)*I[0],Q@np.kron(X[:,j],Y[:,l])%P)%P)
    Z,p=rr(np.concatenate([J,np.array(rhs,dtype=np.int64).T],axis=1))
    nr,nc=J.shape;assert len(p)==nr and max(p)<nc
    sol=np.zeros((nc,len(rhs)),dtype=np.int64)
    for i,j in enumerate(p):sol[j]=Z[i,nc:]
    free=[j for j in range(nc) if j not in p]
    K=np.zeros((nc,len(free)),dtype=np.int64)
    for k,j in enumerate(free):
        K[j,k]=1
        for i,rj in enumerate(p):K[rj,k]=-Z[i,j]%P
    assert len(free)==C0 and np.all(J@K%P==0)
    F=weight@np.concatenate([sol,K],axis=1)%P
    rt=len(rr(trueT)[1]);rtf=len(rr(np.concatenate([trueT,F],axis=1))[1])
    rawdim=(r0+h)*(C0+C0+1);ambient=A*B*(C0+1)
    if upper:assert rtf==Wdim and (ambient+2*C0)//(2*C0+1)==r0+h
    else:assert rt==h*(A+B-h) and rtf-rt==h*C0+h*(h-1) and ambient//(2*C0+1)==r0+h
    print("UPPER" if upper else "LOWER","A,B,C",A,B,C0+1,"old J",len(J),"new T",rt,"augmented",rtf,
          "critical",r0+h,"raw",rawdim,"ambient",ambient)
check(5,9,1,True)
print("PASS exact old overcomplete mixed binary/triple geometry")
```

Actual exit code0:

```
UPPER A,B,C 5 9 13 old J 264 new T 13 augmented 22 critical 24 raw 600 ambient 585
PASS exact old overcomplete mixed binary/triple geometry
```
