# Ordinary odd B, even minimum A: actual triple-group old perfect, private-source separation and upper shared tilt

Mathematical addendum to actual common-J and multiple-new paired proof series:
lower even A ac427db58ca48e75aaad835a485d28fb288af5c9927c6936bb35d68aa1b6183f; lone binary lower 257e6a7b28553cf88ab785bc6bb060d7a58d6217634fb334f7f46d84cdd18688; upper paired 4ab75f5cc3d23b4d56b96772cd58953165bbeadd280008b5c283fd57658698d8; upper lone binary eb0385f075657e77e085c5cfab94aa763c981dc98267d06b0ca913801cd7d05b. We give new genuine odd-B geometry and actual transfer for both residue classes B=3 or1 mod4 with even A≥6. Uses accepted earlier pair/neutral-free ordinary proof only as mathematically stated, pending independent review. No claim for odd A and odd B simultaneously, other C offsets, or whole AOP. No Lean.

## 1. Theorem and exact scope

A=2k even≥6, odd B=2m+3, C0=A+B−2, C=C0+1, r0=AB/2 integer, N=floor(m/2), l=m mod2. Thus m binary groups and one triple group, pair 2N binary groups leaving l∈{0,1} lone binary group. The two B residue cases are l=0 for B≡3mod4 and l=1 for B≡1mod4.

Lower: take h≥1, A≥4h+2, s=A−2, Lsel=h(A+h−3), Rres=ceil((A−h)/(A−4h)). Assume N≥2Lsel+h Rres+(3+2l)h, (r0+h)(2C0+1)≤AB C. Then actual ordinary tangent spans at r0+h independent. For A=6 this allowed h exactly1; its special scalar mode has a separate proof below. At larger even A, k≥4. For true floor take h=(k−1)/2 if k odd, h=k/2−1 if k even, with B large enough that (A−4h)B≥h(4A−6); actual fraction below h+1 as previous.

Upper: j=ceil(A/4)=ceil(k/2)≥2. Assume m≥j and N≥(k−1)+l ceil((A−2j)/2). Then true ambient fills at r0+j. For true adjacent ceil need (A−4(j−1))B>(j−1)(4A−6). Combining lower/upper and explicit large B guards gives ordinary all-ranks for every even minimum A≥6 and odd B sufficiently large, C=A+B−1. A4 on same aspect is prior ordinary four-family proof, not needed here. Both halves do not rely on numerical rank. All spaces over C.

## 2. New actual old perfect configuration for odd B, including triple group

Let V=A-space split additionally into k fixed binary slabs V_a for use ONLY inside the triple group's old factors. Decompose B into m binary groups and triple group B_T of dimension3. For each binary group g take A old labels with actual A factors eigenbasis of regular semisimple D_g, eigenvalues d_{g,i}, B factors (1,d_{g,i}) in group g. In triple group take 3 old labels per A slab a, A factors x_{a,i} distinct lines in V_a, B factors y_{a,i} a basis of B_T, generic between slabs so each y_{a,i} has all coordinates nonzero in every other slab's y basis. Thus total old ordinary 2km+3k=r0. Shared old pure S0 direct by binary groups/triple slabs, dimension r0. Core quotient W0 direct sum W_g≅V for binary groups via (U,V')↦V'−D_g U, and W_T=⊕_a W_a, W_a=(V_a⊗B_T)/span{x_{a,i}⊗y_{a,i}} dim3.

The relevant true old projected core tangents:
* binary owner in group g: full W_g (same prior proof), planes span{x_i,D_h x_i} in other binary h, and actual B-arm image of x_i⊗B_T into W_T. The last dimension3 on nonempty open: witness x_i in one slab a distinct from all three old x_{a,i} lines, giving injective x_i⊗B_T mod three pure radials (expand in y_{a,i} basis). Generic x_i ensures. Total C0=A+2(m−1)+3.
* triple owner (a,i): within own slab W_a full3 since its literal A/B matrix tangent intersects 3-radial span only own radial (expand y basis, other x lines distinct). In every other A slab a' within triple group, A-arm image V_{a'}⊗y_{a,i} dim2, injective modulo its three pure radials: y has all nonzero components in y_{a',j} basis, so a common A factor lying in three different x lines would have to be zero. Thus true own triple part dim3+2(k−1)=A+1. In binary group g the actual B-arm plane span{x_{a,i},D_g x_{a,i}} generic dim2. Total A+1+2m=C0. All subspaces direct by these group/slab decompositions, physical arms only.

Last C0-space = common S dim A−2 plus one binary private V_g of dim2 per binary g, and private V_T of dim3 for triple group, total A−2+2m+3=C0. Binary ordinary z_{g,i} Vandermonde as prior, basis of Z_g=S⊕V_g. Triple z_{a,i} arbitrary actual labels in Z_T=S⊕V_T (dim A+1), with their projections v_{a,i} forming a basis of V_T within each slab a (open).

Define old J:⊕ actual U_i→C0⊗W0 by Σ z_i⊗u_i. It is an isomorphism at a common actual open, established by the following exact block facts.

In binary W_g, own owners give Z_g⊗V. Modulo Z_g external binary h blocks same commutator square (invertible if [D_g,D_h] full). Extra triple external block V_T⊗V square (3k planes×2). Nonempty open full rank: take D_g block diagonal over A slabs with no x_{a,i} eigenline; then each triple plane spans V_a, and its three actual projected v_{a,i} basis yields all V_T⊗V_a independently. Sum direct over slabs. This is permitted for any free primary D_g; any secondary D_g in a paired construction can approach this chosen regular semisimple matrix by taking its primary diagonal basis conjugated to it and partner perturb parameter γ sufficiently small, so same nonempty rank open on actual paired product. No use incompatible fixed eigenbases.

In W_T, own triple J_TT fills Z_T⊗W_T with iso on true own triple blocks. Nonempty witness: within triple geometry, view the k A slabs as binary groups and B_T as core space of dimension3. Choose y_{a,i} eigenbasis of arbitrary regular semisimple 3×3 matrices T_a, x_{a,i}=(1,eigenvalue) in binary A slab, all pairwise core commutators invertible (generic as prior), and choose last Z_T decomposed into a local common dimension1 plus k binary spaces, choose corresponding local Vandermonde labels. This is exactly earlier old-perfect J proof with binary groups swapped A/B and preserved core3; local last dimension1+2k=A+1. Thus actual J_TT iso. Triple marks still free z_{a,i} in Z_T, so intersect with additional v_{a,i} basis and any stated generic f interpolation conditions below; those are separate nonempty opens in same triple factor product. Cross y basis nonzero coordinates also open, satisfied generically. Modulo Z_T each external binary h block maps into V_h⊗W_T, square (2k owners×3). Nonempty iso witness: choose x_{h,i} basis with two distinct lines per A slab avoiding its three triple x-lines, then x_{h,i}⊗B_T projects onto entire W_a for each such owner. Their two private (1,d) vectors independent. Direct across slabs fills exactly. Again regular semisimple D_h with such eigenbasis, and same limiting-to-secondary nonemptiness.

Thus all own and external blocks full rank by finite open intersection in common parameter product. In particular during later paired binary zero-pole limit only binary-to-binary paired commutators singular; all triple external square blocks are required invertible ALREADY at zero limit, which is a nonempty open witnessed on the same paired parameter family by preceding small γ argument. They remain finite upon ε perturb. All off-pair binary matrices likewise inverted generically. After ε nonzero, actual J iso. This proves old perfect (A,B,C0;r0) in this odd B mixed-group geometry with no extrapolation from binary dimensions.

## 3. Actual inverse transfer with triple data and common-span tilt property

Choose alpha=0 or1 for groups (paired binary opposite). Actual controls λ_i on each owner =alpha_group ℓ(s_i), where ℓ first S coordinate and s_i S-component of its z_i. Binary λ=alpha d² as prior. Triple v basis per slab lets define f_a∈V_T^* by f_a(v_{a,i})=ℓ(s_{a,i}); all k f_a arbitrarily variable via free triple z S-components, independently of v basis. For lower choose their differences span min(3,k−1); if k=3 additionally require their common-scalar kernel line z0 (where all f_a(z0) equal) have all three v_{a,i} coordinates nonzero in every slab. These are nonempty opens (choose f differences rank, then arbitrary v bases) compatible with J_TT iso and external conditions in same triple product. For k≥4 the only z with all f_a(z) equal is zero.

Define actual F(z⊗q)=Σ λ_i (J^{-1}(z⊗q))_i. Binary-to-binary component formula same prior; for external group the effective weight is (alpha_external−alpha_receiver)ℓ(s_i) because its raw S-components canceled by own-group inverse, and applying ℓ to any own-group tensor gives exact sum of actual weights. This own interpolation identity works for triple own J_TT even though each U_i is not full W_T: since its map into Z_T⊗W_T is iso using only own actual columns, for z in Z_T its inverse core-weighted sum equals (alpha_T ℓ(z))q_T. It only requires that λ evaluate a linear functional on its own Z_T labels, not individual owner full tangent. This proves same-alpha external cancellation EXACTLY also for triple private source. It also proves the tilt identity whenever final core q_g belongs the genuine new local B-arm space: tilt all actual z labels in one group by a linear graph map on its S component (zero on V_g or V_T), then own J_gg remains iso onto tilted own span tensor W_g (linear injective graph transform). The actual fixed λ still evaluates the transported own linear functional. For s∈S and q_g∈L_g (actual B arms),

    F_g(tau)(s⊗q) = −tau F_g(tau)(Htilt_g(s)⊗q) modulo L_g

in a selected group; unselected groups give zero modulo L_g. Actual old J(tau) invertible near zero. These identities underpin upper triple tilt and lower shared/cross tilt; all are literal inverse-induced maps.

## 4. New ordinary marks: actual raw/radial/kernel geometry in odd B

For h or j new owners choose independent x_j∈V, X their span. Fix e3∈B_T generic with all coords nonzero in each triple slab's y basis. New y_j has binary components (0,t_gj) and triple component t_Tj e3, all t entries nonzero; binary t rows alone full column rank (possible ample m). New initially e_new. Then projected q_jl in W_g binary are t_g,l x_j, and in W_T they are t_T,l q_T(x_j) where q_T:V→W_T maps x⊗e3. Binary coordinates alone prove all q_jl independent from X and t, P=span diagonal dim number new. Old U_i∩P=0 by generic X avoidance of binary external planes and nonzero t (for binary owner choose other binary group; for triple any binary); total old source K_old=J^{-1}(C0⊗P).

Actual local B-arm spaces L_g=X+D_g X in binary groups (dim2h or2j under pair or lone generic conditions), and L_T=projected X⊗B_T. The latter map injective generically: witness X span one vector each in distinct A slabs (h,j≤k), each line not any triple x-line, literal projection x⊗B_T iso onto W_a. Direct by slabs. Thus L_T dimension3h or3j, nonempty open same common X product, not claiming full projection for arbitrary X. Actual total T = direct sum local B arms plus global A arms (Σ_j t_gj a_j, in triple q_T(Σ_j t_Tj a_j)).

For lower, binary reserve conditions from base suffice: if Σ t_gj a_j lies in H_g=L_g+E_g for all reserved binary groups, every a_j∈X. This implies any true A-arm intersection with the sum of B arms yields a_j∈X, whose A-arm tuple can be absorbed by ordinary B-arm variations in ALL groups including triple (actual identity x_l⊗y_j). Because actual projected X⊗B injective on every binary and triple piece, these are exactly usual h² raw kernel parameters. Hence true total new core tangent dimension h(A+B−h). For individual new owner j only usual radial relation survives: from reserve a_j∈X, other x_l contributions binary cannot be canceled by single B arm except own x_j since X⊕D_gX direct. Intersection with P exactly <q_jj> by comparing binary t columns (full rank) exactly as base. The new reduced kernel therefore h(h−1) true independent cross relations q_jl in owner j B arm minus same in owner l A arm. All q_jl independent modulo diagonals by binary rows. No extra hidden triple deficiency. These are the exact kernels consumed later by old and new last motions. Upper needs only T containing local B arms, not lower independence.

## 5. Lower: uniform private source separation of extra triple and optional lone binary

Pair 2N binary groups exactly as base lower or lone-binary extension. Triple alpha1; optional lone binary D0 alpha1, free regular semisimple. Choose all reserve binary groups alpha1 so their F on either unpaired private source identically zero (same-alpha interpolation §3). Need inject extra unpaired private source

    Eextra=(V_T⊗P) ⊕ (if l=1, V_0⊗P)

dimension (3+2l)h. Choose at most that many TEST binary groups (each own independent pair, primary alpha0) un-tilted, to prove inject into their V/H_g jointly. Other dedicated selected/probe/reserve pairs as base.

### 5a. Exact triple-source output at a block-diagonal binary test

Choose target test D_g diagonal in global A slab coordinates with distinct entries and no triple x_i eigenline (can choose triple x_i both coords nonzero generically). For each slab, its three triple owner planes span full V_a and v_{a,i} basis V_T. Thus external triple block inverse in W_g sends input z⊗q_g to components γ_{a,i}(z) (q_g)_a, where γ are coordinates of z in v_a. Effective scalar weights λ= f_a(v_{a,i}) since triple alpha1 vs test alpha0. Therefore for new-source index j isolated by t_g=e_j, triple contribution is exactly

    w_T(z_j)= ( f_a(z_j) (x_j)_a )_a

(independent of test diagonal eigenvalues). If no lone binary, this is all. If lone D0=T0 diagonal in same A coordinates, use T0 distinct plus derangement Pperm with cycles (1,3,5) and a cycle on remaining coordinates (2,4,6,7,...). Take test D_g=Tdiag'+δK, [K,T0]=Pperm as lone-binary proof. The triple block stays invertible near δ=0 and its output tends w_T. The lone output from (u_j,v_j)∈V_0 is EXACTLY

    w_0=(v_j Dv−u_j Du)x_j,
    Dv=T0+Pperm T0 Pperm^{-1}, Du=Pperm T0 Pperm^{-1}T0.

The two diagonal coefficient vectors Dv,Du independent modulo subspace of diagonal vectors constant within each A slab: explicit test on coordinates 1..6 choose values (1,2,3,4,5,6), with permutation action row successors 1→3→5, 2→4→6 giving first two slab paired differences (sum,product) (−2,−5), (−2,−9), independent. (Choose convention Pperm to implement these successors; other coordinates distinct.) Thus no nonzero combination of lone contributions cancels a nonconstant slab-constant triple coefficient modulo global constants. If k≥4, f differences span3, so 3+2l diagonal directions from extra sources are independent modulo constants. If k=3, they span 2+2l independent modulo constants, exactly ONE scalar triple kernel line z0, lone input zero there. Generic X with full-support columns has the following uniform property: for each x_j, the span of x_j and the corresponding 3+2l (or 2+2l) independent diagonal-image vectors meets X only in x_j. This follows choose other h−1 vectors generic avoiding that actual span modulo x_j; dimension sufficient A−h≥3+2l for k≥4 and ≥2+2l at A6,h1. Each a straightforward nonempty rank-open and finite intersection.

Therefore for any nonzero extra private source tuple, isolate an index j with nonzero (z_j,u_j,v_j) by t_g=e_j (nonempty rank-test witness only), yielding in the diagonal-test limit w=w_T+w_0 outside X, EXCEPT k=3 when its only triple coefficient lies on scalar z0 and lone zero. We treat that exceptional case explicitly next. For ordinary separated case choose actual D_g spectra Tdiag' so w outside X+Tdiag'X and all 2h-row minors [X,Tdiag' X] full, exactly lone test argument: generic X all h-row minors; pick h coordinate quotient directions avoiding w and support diagonal there, perturb freely to distinct and all 2h-row minors (each determinant polynomial has nonzero product-of-h-minors coefficient). At small δ actual D_g near diagonal; triple output continuous, lone exact as above, hence w outside L_g. If no lone, choose D_g diagonal exactly and no δ needed. Then choose actual partner pole E_g tending to any 2h coordinate span avoiding w in V/L_g, with source coker rank: previous even lone-source §3 coordinate-limit grouping h 4blocks with one selected coordinate per half, other coordinates unselected, coker restrictions on 2h unselected coordinates from the full row-minors, so actual full-support rankone and small γ partner preserve condition. Thus actual w outside H_g. All test data allowed on independent pairs; denominator invertibilities actually used above.

### 5b. k=3 scalar triple mode: actual off-slab derivative removes it

Here A6 and h=1, X=<x> with all coords nonzero. For a nonzero z on common-scalar kernel line z0, f_a(z)=c all slabs, so diagonal test transfer c x vanishes modulo X. We do not count that as injective. Choose slabs a,b with f_a−f_b nonzero. The coordinates γ_i(z) in v_{a,i} all nonzero by earlier generic condition. Put c_i=γ_i(z)(f_a−f_b)(v_{a,i}); some c_i nonzero, and sum c_i=(f_a−f_b)(z)=0. At diagonal D_g=Ddiag, triple external actual plane for owner (a,i) uses basis x_{a,i},Ddiag_a x_{a,i}. Perturb D_g by δK whose sole cross-block initially K_{b,a}:V_a→V_b, all other blocks zero. Differentiate true square external triple inverse in W_g. Base owner component is γ_i(z) x_a (x_a projection of x). Its coefficient along actual Ddiag_a x_{a,i} is b_i=γ_i(z) det(x_{a,i},x_a)/det(x_{a,i},Ddiag_a x_{a,i}). Off-slab displacement of this plane component is K_{b,a}x_{a,i} b_i. To preserve the true source equation z⊗x, the inverse in target slab b cancels these contributions using the actual v_{b,i} basis; applying its compensation weights gives scalar f_b(v_{a,i}) for each displaced term. In a, no derivative contribution because the perturbation is off-block and the own v-basis is invertible. Thus the exact derivative of F on scalar mode, after subtracting constant c x, is in slab b and equals

    K_{b,a} Q x_a, where
    Q(y)=Σ_i c_i x_{a,i} det(x_{a,i},y)/det(x_{a,i},Ddiag_a x_{a,i}).

This follows differentiating same actual inverse equation, not creating independent tangent entries. Three traceless rank-one maps x_i det(x_i,·) are linearly independent for three distinct lines in dimension2: normalize x_i=(1,t_i), coordinates of matrix proportional to (1,t_i,t_i²), Vandermonde independent. Denominators nonzero, some c_i nonzero; hence Q nonzero. For generic shared x, Q x_a≠0. This can be witnessed uniformly for diagonal spectra: denominators all share scalar difference of the two slab eigenvalues, so Q up to nonzero scalar independent of those distinct values (given each x_i has both coordinates nonzero). Thus choose K_{b,a} to send Q x_a to any nonzero vector in slab b. This vector lies outside X+Ddiag X: x full support, and a linear combination x,Ddiag x supported only in b would vanish on at least two outside coordinates with distinct eigenvalues, forcing both scalars zero. Pick diagonal eigenvalues generic as in §5a so all 2h-row minors of [X,Ddiag X] nonzero. If extra lone binary D0 present, choose K nearby generic so [K,T0] invertible (all zero-diagonal commutator entries available, derangement witness), preserving derivative outside L open. This ensures the test rank formula defined for BOTH source types, though lone coefficients zero in this scalar case. At small nonzero δ, (F(z⊗q)−c x)/δ tends to the computed nonzero outside L derivative. Choose actual partner E_g coordinate-limit as prior to avoid this derivative class, source pair coker full. Small δ plus genuine partner parameters retain F(z⊗q) outside H_g (c x inside L_g throughout). This is the missing scalar mode, now genuinely separated. A6 k3 uses exactly this extra test when nonzero lone/other triple coefficients don't already separate by §5a. No tensor-level defect inferred from earlier diagonal zero.

### 5c. Finite combined tests, same-tuple rank, real second Schur

For each nonzero tuple in Eextra, §5a or §5b gives a permitted actual test pair and t row such that its output nonzero mod H_g. Fixed generic triple data, X, and D0 if present have uniform properties as proved, test pair choices otherwise independent. Induct on dimension of common kernel of successive test maps, choosing one actual different pair to escape a surviving vector, at most (3+2l)h pair tests. This yields one nonempty algebraic rank-open of the combined map to ⊕ test V/H_g on the common actual parameter product (only rational invertible block maps, H basis append). Test t rows may use zeros for a rank-open witness; final all nonzero by intersection. Test pairs disjoint from all dedicated shared/cross selected+probe and reserve pairs, actual primary free, other rank opens all separately nonempty in same irreducible full product. Require all triple external block maps invertible and all other offpair zero-limit commutators invertible simultaneously as §2. Reserve alpha1 gives exact zero of both extra private sources, and (RES) remains actual by base disjoint reserve rotations. Selected shared+cross probe rank opens same as base, binary-only, and their derivative columns vanish mod local L in all unselected groups including triple by §3.

At common zero-limit pair data, multiply all paired private V_g⊗P source columns by ε (leading E_g). Extra unpaired private columns finite (triple square maps and lone offpair invertible) with actual tested injectivity, arbitrary spill other groups; reserve zero. Shared+cross derivative columns finite supported modulo L only in selected binary groups, same exact rank injection mod H there as base. Any relation of these limits modulo actual new T: inspect reserve groups, where extra and derivative zero mod L, paired E present; RES forces every common A-arm parameter in X, so already local L including triple. Inspect test groups modulo H: derivatives zero, paired E killed, combined extra injection forces all extra coefficients zero. Then selected mod H kills every shared/cross coefficient by base rank witness, and paired E disjoint L kills rest. All desired combined source columns independent modulo actual T. Append genuine T basis (binary L, triple projected X⊗B_T, common A-arm columns on complement X) as in §4. Nonzero limiting minor ⇒ choose ε actual nonzero with J iso and all ranks. Tilt only original selected binary groups using base Htilt:S to their dedicated offpair probe V; actual J(tau) remains iso. Exact own-span identity (including untouched triple) shows tau^{-1} shared/cross columns have computed derivative mod L. Choose actual tau nonzero with full combined injection. Thus F on all C0⊗P and all true cross test vectors independent modulo T in same literal tuple.

Finally move actual old last marks by σ λ_i into e_new. Old C0 source kernel consumed by F injective modulo T; only exact K_new remains, from §4. Move new last labels e_new+ρ w_j, w_j distinct multiples of one S basis vector as in base. Actual derivative on cross pair q_jl is upper (w_j−w_l)⊗q_jl; cancel with old actual J inverse, yielding exact true remaining cokernel −σF((w_j−w_l)⊗q_jl) modulo T+F(C0⊗P), joint independent by preceding. True first-order Schur lifts all h(h−1) actual raw relations. Shared radial fixed, reduced dimension exact, raw rank (r0+h)(2C0+1). This handles both residue cases and A6 special, not only individual source nonvanishing.

## 6. Upper: true triple target quotient and independent shared tilts of both extras

Use j=ceil(A/4)=ceil(k/2)≥2 new owners, actual X, y as §4. Pair binary groups using prior all-minimum upper pair pole result (4/2 blocks for even A), paired private sources surj modulo actual binary L_g at ε leading, finite contributions to unpaired triple and possible lone binary. Set unpaired triple alpha0, lone binary alpha0 if present. Need only fill their targets, not source injections. Dedicated primary alpha1 probe pairs below.

For triple W_T, fix R_a=image of V_a⊗e3 in W_a, dim2: each y basis coefficient of e3 nonzero, so any x⊗e3 in old pure radial would force x parallel all distinct x_{a,i}, contradiction. Let R=⊕ R_a. The residual W_a/R_a dim1 corresponds to actual nonzero bilinear functional on V_a⊗(B_T/<e3>) annihilating three pure x_{a,i}⊗(y_{a,i} mod e3). Those projected y lines pairwise distinct because e3 outside any pair span, and x lines distinct. A rank-one functional vanishes on at most two of the three (each of its half-functionals can vanish on at most one distinct line). Thus this 2×2 functional is nondegenerate. For shared generic x_j, its row evaluations x_{j,a} on the 2-dimensional B_T/<e3> are arbitrary two parameters per j,a; hence the k×(2j) matrix of actual B-arm projection to ⊕ W_a/R_a has full row rank k nonempty since 2j≥k. Thus genuine L_T+R=W_T. Also each R_a spanned by row q_{j,T,a} since j≥2 and x_{j,a} generic span V_a; global q_{jj,T} in L_T with all nonzero t_Tj. Therefore ANY one slab R_a can be omitted and still L_T+sum all OTHER R_b=W_T: take those global q_j,T linear combinations and subtract other row components. At most k−1 genuine probe transfers onto the remaining row R_a's suffice, not all output dim many.

For each chosen slab a take dedicated independent primary binary group p alpha1. In test witness choose its A eigenbasis two vectors in every A slab, avoiding triple lines (nonempty); its external B_T plane from each such owner is full W_a. Its private last v directions (1,d1),(1,d2) per slab basis. Actual inverse on triple target for v-direction (0,1) combines scalar weights d1²,d2² on those own two basis directions to give multiplier exactly d1+d2 on W_a. Triple own interpolation alpha0, so no subtraction. Choose distinct eigenvalues with sums1 in target slab and0 elsewhere (all globally distinct possible by finite avoidance). Then TRUE v transfer on q_T gives its row q_{T,a}, all other slabs zero. With the j new source vectors, row span R_a actual. This is a nonempty rank-open rank witness for chosen probes jointly covering W_T/L_T (append actual local B-arm basis). Probe primary free and partner chosen afterward; disjoint different pairs, so common parameter open with other pair and off-pair triple block inverses. No arbitrary projections into triple quotient assumed.

If lone binary exists also, dimension q0=A−2j of its quotient V/L_0. Choose quotient basis from eigenbasis coordinates. Partition into groups of size≤2. Generic X restrictions to any two coordinate rows independent (j≥2), hence actual off-pair v-transfer degenerating to diagonal projection onto these chosen coordinates spans the corresponding one or two quotient basis vectors on P. Actual arbitrary diagonal projection is available from odd-cycle derangement near-diagonal D_probe as previous lone upper (A even≥6 cycles 3,A−3). Use ceil(q0/2) dedicated primary probes, disjoint from triple probes. This is nonempty open in respective actual data. Number of S basis directions needed total (k−1)+ceil(q0/2)=(k−1)+(k−j)≤A−2=s, since j≥2. Thus can allocate DISTINCT S coordinates to every chosen triple-row or lone-quotient probe, no competing shared-mode source columns. N guard supplies all dedicated pairs.

Choose simultaneous common actual data and ε perturb as prior. Tilt ONLY triple group Z_T and (if present) lone binary Z_0 by Htilt maps on their S components, taking each of those separately allocated S basis coordinates to its designated probe's v-coordinate, zeros on every other coordinate. In each selected target, actual old own span graph and interpolation identity §3 gives exact shared-source derivative modulo local L as negative actual offpair probe. Untilted paired groups zero on shared sources modulo L. Because source S coordinates disjoint across the two targets and local tests span each quotient, combined shared S⊗P derivative surj onto unpaired quotient(s); no cross-target dependence. ε-scaled paired private columns lead full paired binary quotients by prior upper; offpair triple and lone maps finite. Thus append all genuine local B-arm bases, get full augmented row rank W0 at limit. Choose actual nonzero ε preserving it, then tau nonzero for tilts (shared columns divided by tau exact derivative) yields actual F onto W0 modulo all local B arms, hence modulo true T. Actual old last σ motion with new last fixed e_new gives triangular full ambient because C0 block actual J onto quotient and F of its kernel fills e_new with new B arms. No lower kernel repair needed for upper. True rank r0+j ambient fills. This completes both odd-B residues for even A.

## 7. Supplemental exact actual finite odd-B replay

The following script constructs actual core old pure radial span S0 from explicit A/B labels (binary groups plus triple A slab labels), computes exact quotient by elimination, computes EVERY old U_i from actual A/B tangent columns, forms full true J, and computes true new T from actual new A/B factors and F transfer/cross test. Two GF1009 finite witnesses: upper A6,B11,C16 (binary count even) and lower A6,B13,C18 (binary odd plus triple); the latter includes the A6 tight case h1, here randomized actual old data rather than the special diagonal derivative. These are small independent actual reduced matrix rank checks, not proof of infinite family. No giant scan. Exact script/output follow.

```python
import numpy as np
P=1009
rng=np.random.default_rng(240107)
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
    k=A//2;m=(B-3)//2;C0=A+B-2;S=A-2; r0=A*B//2; M=A*B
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
        Y=rng.integers(0,P,(3,3));inv(Y)
        V=rng.integers(0,P,(3,3));inv(V)
        eig=rng.choice(np.arange(1,P),3,replace=False)
        for i,t in enumerate(eig):
            x=np.zeros(A,dtype=np.int64);x[2*a:2*a+2]=[1,int(t)]
            y=np.zeros(B,dtype=np.int64);y[-3:]=Y[:,i]
            sv=rng.integers(0,P,S)
            z=np.zeros(C0,dtype=np.int64);z[:S]=sv;z[-3:]=V[:,i]
            if m in tilt:z=(z+tilt[m]@sv)%P
            olds.append((x,y,z,0 if upper else int(sv[0])))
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
    assert p[:len(J)]==list(range(len(J)))
    F=weight@Z[:,len(J):]%P
    rt=len(rr(trueT)[1]);rtf=len(rr(np.concatenate([trueT,F],axis=1))[1])
    rawdim=(r0+h)*(C0+C0+1);ambient=A*B*(C0+1)
    if upper:assert rtf==r0 and (ambient+2*C0)//(2*C0+1)==r0+h
    else:assert rt==h*(A+B-h) and rtf-rt==h*C0+h*(h-1) and ambient//(2*C0+1)==r0+h
    print("UPPER" if upper else "LOWER","A,B,C",A,B,C0+1,"old J",len(J),"new T",rt,"augmented",rtf,
          "critical",r0+h,"raw",rawdim,"ambient",ambient)
check(6,11,2,True)
check(6,13,1,False)
print("PASS exact mixed binary/triple old geometry")
```

Actual execution exit code 0:

```
UPPER A,B,C 6 11 16 old J 495 new T 30 augmented 33 critical 35 raw 1085 ambient 1056
LOWER A,B,C 6 13 18 old J 663 new T 18 augmented 35 critical 40 raw 1400 ambient 1404
PASS exact mixed binary/triple old geometry
```
