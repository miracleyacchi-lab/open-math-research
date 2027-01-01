# Square first-two axes, arbitrary bounded negative shift: lower rank by multi-dimensional missing-source reservoir

Status: proposed mathematical lower-rank result, not a completed all-rank classification for negative shifts Δ≥2. Preserves previously accepted negative-one case separately. No Lean claim. The boundary uses the existing actual CP0250 plus the sibling negative-one interpolation lemma; numerical diagnostics are not used to extrapolate an unbounded theorem.

## 1. Exact scope and critical arithmetic

Let a≥4, p=a−1, integer 2≤Δ≤p−1=a−2, and b≥2. Put
\[
 c=p(b+2a-3)-\Delta,\quad K=p(2a-3)=2p^2-p,\quad r_0=apb,\quad r=r_0-\Delta.
\]
In the actual four-factor format (a,a,b,c), ambient N=a²bc and affine tangent dimension S=a(b+2a−3)−Δ. We prove the tangent columns at rank r independent, i.e. expected affine dimension rS, for every such a,b,Δ. Indeed
\[
 N-rS=\Delta(a(2a-3)-\Delta)>0.
\]
If \(ab>(\Delta-1)(a(2a-3)-\Delta)\), equivalently \(S>\Delta(a(2a-3)-\Delta)\), this r is the **true floor rank** and r+1 the true ceiling. At equality r+1 is perfect and r is one below the true floor; outside the strict gate no assertion is made that r is the true floor. The old perfect theorem projected from c+Δ gives fullness at r0, but does NOT by itself give fullness at r0−Δ+1 for Δ≥2. The higher intermediate ranks/true ceiling remain separate.

## 2. Physical center, multiple missing marks, exact central rank

Use a D cells c′=0,…,p, A dimension a, B rows i=1,…,b. In C take U basis \(f_{i,r}\) r=1,…,p and common actual H dimension K−Δ. Fix a distinguished source row i0. Source cell0 has p marks per ordinary row, but DELETE Δ marks at i0 (the last Δ mark labels); every other cell-row has all p. Thus total apb−Δ. Let \(f_{*,t}\), t=1,…,Δ, be those omitted U labels. Source present C marks are \(w^0_{i,r}=f_{i,r}+h^0_{i,r}\). Non-source graphs are
\[
 w^e_{i,r}=f_{i,r}+\sum_t \gamma^e_{i,r,t} f_{*,t}+h^e_{i,r}
\]
when the label is not one of the missing labels, and \(w^e_{*,t}=f_{*,t}+h^e_{*,t}\). All H marks in one literal factor, all γ free. Ordinary A marks at each full row form a hyperplane basis; the source missing row marks span a plane P^0_i0 of dimension p−Δ and codimension Δ+1. The D/B centers are coordinates.

Impose generic ordinary A outsider conditions as in the single-missing proof: each normal row mark outside every other full row hyperplane of its own cell, every cross-cell mark outside each full receiving hyperplane on its same row, and each source normal mark nonzero modulo P^0_i0. These are nonempty finite polynomial opens of the structured frame space below. Every source/non-source present C graph is independent because its projection to U has the appropriate independent triangular basis. The rowwise exact core quotient follows directly from actual A/B/C replacements: in any full cell H per row; in source0 C/W_C^0≅H⊕span(f_{*,t}) of dimension K at normal rows and a (Δ+1)×K main block at missing row. The extra quotient at that source missing row for each normal source mark is
\[
 \left[(A/P^0_{i0})/\langle [a^0_{i,r}]\rangle\right]\otimes\langle w^0_{i,r}\rangle,
\]
dimension Δ, from its one-dimensional B-replacement A line modulo the missing plane. These labels are separate in the C graph decomposition; a source missing-row mark contributes the whole Δ+1 A quotient against its own C label by actual A replacements, hence no such reservoir on it.

The exterior D replacement columns at any normal row are p² per receiver, at missing row p² in source and p²−Δ per non-source. They are independent modulo respective core center, on a nonempty open: at a normal row set γ there zero and missing labels' H marks zero for this witness, choose p² independent H differences from source baseline (possible since K−Δ≥p²). Every receiver has the same invertibly related differences. At source missing row, choose p² projected C quotient vectors independent by assigning independent H parts of the p² incoming marks' differences (possible since K−Δ≥p²); missing-label marks can keep their required independent f_{*,t} coordinate. The non-source missing-row exterior list p²−Δ is also obtained by independent H differences relative to its own row graph marks; for each specific receiver, set its row H graph marks zero and assign independent H vectors to all incoming marks on that row except absent source labels. These examples show each rank minor separately nonzero on the same physical parameter space. The special source missing-row exterior has no reservoir component for any normal label, because all its C marks use only its row labels plus H and omitted labels. All opens meet.

The central kernel consists exactly of ordinary same-row partner swaps. For a present point in a full or normal row, its two-factor A/B tangent intersects the W=A⊗B row-spans P^c in its own p-dimensional hyperplane (outsider conditions eliminate other rows); for a present source missing-row point intersection dimension p−Δ. Subtract the own radial and use the independent C labels, then exterior independence. The exact count is
\[
 \ell = ap(p-1)b-\Delta(2p-\Delta-1),
\]
because source missing row has (p−Δ)(p−Δ−1) instead of p(p−1) relations. The central rank is rS−ℓ.

After exterior, normal non-source receiver quotient dimension \(p(p-1)-\Delta\), source receiver adds Δ further independent f_* quotient directions, and the source missing-row reservoir per outer input row has dimension pΔ (p separate C labels).

## 3. Compatible A and B/D outer structure, source reservoir coordinate equations

Take a boundary set containing i0 of b0 rows, and a derangement σ of ≥2 complementary outer normal rows; let j=σ(i). Use exactly the square negative-one structured A normals, with the extended missing-plane annihilator:
\[
 P^0_{i0}=\ker m\cap\bigcap_{t=1}^\Delta\ker y_t,\quad y_1=n',\qquad
 \pi_i^{c'}=n+t_i n'+\beta_{c'}m .
\]
Here \(m,y_1,\ldots,y_\Delta\) form an independent covector system, n outside their span, possible because Δ≤p−1. Distinct scalars t_i across outer rows and β_c′ across cells. The source missing plane has the required p−Δ dimension, any independent boundary center marks spanning it can be represented by choosing a basis of its annihilator. Choose outer A bases inside these normals with m nonzero and distinct normalized values \(x_{i,r}^{c'}=n'(a_{i,r}^{c'})/m(a_{i,r}^{c'})\) in each row-cell. This gives all outer same-cell different-row and same-row cross-cell outsider conditions; impose the remaining outsider conditions involving boundary rows generically, as in the square proof. Their nonempty opens are obtained by choosing the boundary row hyperplane/mark or n,t_i,β and frames freely, and do not restrict the local full-rank endpoint (Section 6).

For source0 outer row i define normalized scalars \(y_{t,r}=y_t(a^0_{i,r})/m(a^0_{i,r})\), \(x_r=y_{1,r}\). Impose that the Δ×p matrix \(\bar y\) obtained by subtracting each row mean has every Δ-column minor nonzero. Also require x_r distinct. These are nonempty opens: on the space of row-sum-zero Δ×p matrices, any specified Δ-column minor can be made identity, with one remaining column minus its sum (possible p>Δ). Each difference x_r−x_s is individually a nonzero polynomial. Choose their finite intersection. Such source A basis coordinates can be realized: on its hyperplane \(\pi_i^0=0\), the independent covectors m,y_1,…,y_Δ restrict independently because n is outside their span. The uncentered column values with m=1, y prescribed of row rank Δ+1 including the ones row give a surjective partial coordinate matrix. Complete it with remaining \(p-\Delta-1\) coordinate rows to an invertible p×p matrix, obtaining the p independent source A marks. Thus these minors are nonempty on the actual source frame parameters for every outer row, not abstract incompatible labels. Normalizing m is an affine chart (m nonzero), and other cells' frame/minor opens remain independent parameters as before.

As in square case, in each outer cell c′ assign its p marks bijectively to all other p D receivers e, with D rate \(1/(\beta_{c'}-\beta_e)\); source uses mark r assigned e=r for e>0. The outer B motion is \(e_i+\tau\beta_{c'} e_j\), source0 adds mark-specific \(\tau x_r e_{i0}\). These are true one-factor paths, outer A,C fixed. All boundary vectors follow arbitrary local paths as below.

The genuine second-order corrected normal map for a same-row partner relation r→s at donor c′, from the earlier square proof, gives outgoing coefficient +κ into mark-r assigned receiver and −κ into mark-s assigned receiver, both multiplying the actual projected C mark. Here
\[
 \theta=m(a_s)/m(a_r),\quad u=a_s-\theta a_r,\quad
 \kappa=(t_j-t_i)n'(u)
\]
are independent of receiver and κ≠0. The partner coefficients identify their entire p−1 relation space with a tuple \(X_{c',r,e}\) spanning \(\sum_{e\ne c'} X_{c',r,e}=0\). This is the exact donor sum condition (D), not an extra assumption. Indeed the p−1 directed edge vectors relative to assigned receiver of r are a basis of the sum-zero hyperplane. The B coefficient difference β cancels the assigned D rate exactly, as before.

For source0, the extra first-order B motion reaches its missing-row reservoir against its own C mark. Its Δ coordinates are given by the covectors
\(\chi_{r,t}=y_t-y_{t,r}m\), which annihilate both missing plane and a_r^0; they form a basis for that reservoir's dual (independence follows from original annihilator basis and m(a_r)≠0). For a partner relation r→s its coefficient in coordinate t is
\[
  (x_r-x_s)\chi_{r,t}(a_s)=m(a_s)(x_r-x_s)(y_{t,s}-y_{t,r})
  =\frac{\kappa}{t_j-t_i}(y_{t,r}-y_{t,s}) .
\]
Thus in X-coordinates the Δ reservoir constraints are exactly
\[
 \sum_{e>0}\bar y_{t,e} X_{0,r,e}=0,\quad t=1,\ldots,\Delta . \tag{B}
\]
The source X outgoing sum zero allows replacing y by \bar y. The Δ independent centered y rows give Δ independent forms on the p−1 sum-zero space; this supplies pΔ independent first-order reservoir images per outer row. For the residual relations satisfying (B), the entire first derivative into missing row lies in source missing plane plus donor mark line and is killed by actual local-missing-row C replacements and outer B replacement into e_i0. All these correction columns, including if the local A,C,D move arbitrarily, have zero projection in every outer B-row for all τ. The remaining D first-order term and its actual C/D corrections use only outer row i points. As in the single-missing square proof, their second-order projection on j is the stated X coefficient map (original row-i terms already in exterior/own C). Consequently no new correction component changes any outer normal target projection; possible boundary-row second-order components can be ignored for injection.

## 4. New common H kernel and multi-parameter normal algebra

Fix one outer pair i,j distinct. In witness at target j set its γ zero, all missing-label H marks zero (only to witness this determinant). Choose p² independent actual H differences \(h^e_{j,r}-h^0_{j,r}\), e>0, r=1,…,p. Their span H_ext is common to all receiver exterior lists. Let F=H/H_ext, dimension p²−p−Δ. Non-source normal receiver quotients are F; source adds Δ f_* directions.

At input i set source h^0 marks zero projected to F and let z_{e,r} be images of basis vectors \(E_{r,e}\) of \(K^{p\times p}\) under a quotient with kernel L of dimension p+Δ, constructed shortly. For this actual H choice source z0=0. Each receiver e's F coefficient transfer is \(\sum_{c'\ne e,r} X_{c',r,e}(z_{c',r}-z_{e,r})\). Introduce the invertible receiver difference-coordinate array Z_e as in the square negative-one proof:
\[
 Z_{r,0,c'}=X_{c',r,0}\ (c'>0);\quad
 Z_{r,e,c'}=X_{c',r,e}\ (c'>0,c'\ne e),\quad
 Z_{r,e,e}=-\sum_{c'\ne e}X_{c',r,e}\quad(e>0).
\]
Hence \(X_{0,r,e}=-\sum_{c'>0} Z_{r,e,c'}\) for e>0. Vanishing of every F component is precisely \(Z_e\in L\).

For each r choose \(w_r\in K^p\) with nonzero coordinates and total \(W_r\ne0\), plus Δ vectors \(v_{r,t'}\) in \(K^p\) satisfying \(w_r\cdot v_{r,t'}=0\). Let L be the span of p single-slice vectors with w_r supported on mark r, together with Δ full array vectors of slices \(w_r\odot v_{r,t'}\). Choose these globally independent (explicit construction below). Each receiver kernel element then has unique expression
\[
 Z_{r,e,c'}=w_{r,c'}\left(A_{r,e}+\sum_{t'=1}^\Delta v_{r,t',c'} B_{e,t'}\right).
\]
Orthogonality makes \(X_{0,r,e}=-W_r A_{r,e}\) for e>0. The donor0 sum rule gives \(\sum_{e>0} A_{r,e}=0\). For c′>0, its donor sum rule, using nonzero w entries, gives
\[
 A_{r,c'}=A_{r,\mathrm{tot}}+\sum_{t'} v_{r,t',c'}D_{c',t'},\quad
 D_{c',t'}=B_{\mathrm{tot},t'}-B_{c',t'} ,
\]
where tot denotes the sum over all receivers e=0,…,p. Substitute into the source (B) system. The centered rows remove \(A_{r,\mathrm{tot}}\) exactly, leaving
\[
 \sum_{c'>0,t'}\bar y_{t,c'}\,v_{r,t',c'}\,D_{c',t'}=0
 \qquad(r=1,\ldots,p,\quad t=1,\ldots,\Delta). \tag{M}
\]
This is a pΔ square coefficient matrix, and we now realize it invertibly with one L.

Use a cyclic bijection \(\rho_{t'}\) of \(\{1,\ldots,p\}\) for each t′, namely \(\rho_{t'}(r)=1+((r-1+t'-1)\bmod p)\). For fixed r the Δ chosen receivers \(J_r=\{\rho_1(r),\ldots,\rho_\Delta(r)\}\) are distinct; choose an anchor \(j_r\notin J_r\). Set \(w_{r,c'}=\epsilon\) on the chosen set and \(1\) on its complement, and
\[
 v_{r,t'}=e_{\rho_{t'}(r)}-\epsilon e_{j_r}.
\]
Orthogonality holds exactly. For ε nonzero and generic, every coordinate w nonzero and W_r=p−Δ+Δε nonzero. The Δ vectors v are independent on the selected coordinates per slice. Moreover the slice vectors \(w_r\odot v_{r,t'}\) are independent with zero coordinate sum, whereas w_r has nonzero sum. Thus all p+Δ claimed L generators are independent. At ε=0 the (M) matrix breaks into independent r-blocks: only unknowns \(D_{\rho_{t'}(r),t'}\) enter that block, with column t′ equal to the t′ selected column of the centered y matrix, and for each t′ the cyclic permutation covers each c′ exactly once. Every r-block Δ×Δ minor nonzero by the chosen actual y condition. Therefore the (M) determinant is a polynomial in ε with nonzero constant term; choose ε≠0 away from its finite zeros. At ε=0 w would have zeros and L need not give the quotient, but we never use that as a physical point. For actual generic nonzero ε the quotient and determinant are both valid. This proves \(D_{c',t'}=0\) for all.

Then \(A_{r,c'}=A_{r,\rm tot}\) for all c′>0, and donor0 sum implies \(A_{r,\rm tot}=0\), thus all A incl receiver0 zero. If \(B_{\mathrm{tot},t'}=T_{t'}\), all non-source B equal T and \(B_{0,t'}=(1-p)T_{t'}\). The source receiver kernel vector at e=0 is \((1-p)\sum_{t'} T_{t'}(w_r\odot v_{r,t'})_r\) on its independent Δ global arrays. Its remaining Δ f_* coordinates are independent free linear functionals of this Z_0, given by \(\sum_{r,c'>0} \gamma^{c'}_{i,r,t} Z_{r,0,c'}\) for t=1,…,Δ. Choose those γ to restrict to independent functionals on the Δ arrays. This is possible with actual free γ at input row (and the target γ already zero). The f_* projection therefore forces every T=0 and all X=0. This is precisely the injectivity of remaining outer normal map under (D),(B).

All these choices witness a nonzero maximal minor of a real physical common-H quotient map for the fixed pair i,j. The allowed physical parameter space of all centers/frames and prescribed outer motions is irreducible: parametrize missing plane by a covector basis, choose its source missing marks by an independent frame, the local full-row frames freely, outer hyperplane normals and bases as above, all H and γ actual independent parameters. Any boundary center graph data are representable on these charts. The nonzero source centered-y constraints, outsider/central rank constraints and this pair's determinant are nonempty opens on it. The witnesses may specialize the shared H missing-label marks to zero only for one pair; all required conditions meet generically by finite intersection. No independent H copies or extra artificial directions are used. Because σ bijective, all remaining outer relation images are jointly independent on their disjoint normal target rows.

## 5. Boundary support, local exact input and global proof

Use the sibling boundary-interpolation argument with Δ missing labels, not a new unsupported local rank assertion. The local literal subspaces are B_loc consisting of b0 boundary rows incl i0 and \(C_{\rm loc}=\langle f_{i,r}: i\in B_{\rm loc}\rangle\oplus H\) of dim p b0+K−Δ. The natural local central quotient maps injectively into the global central quotient: on boundary rows the source normal and non-source C/W_C quotient maps are the same graph-coordinate maps; outer U labels have distinct coordinates and cannot affect a vector with zero outer U components. Same for missing-row main block and separate reservoir labels – those of outer source normal marks carry their own distinct outer f_{i,r}, so no vector supported on local C has their coefficients. Exterior columns on any boundary row originate from points on that very row only and unchanged. Thus the local quotient identifies with its own boundary support and projects to zero on all outer normal rows and outer-label reservoirs. This is exactly the proof for one missing mark extended to Δ independent f_* labels, with no duplicated H. The same argument works for any vector in the literal local ambient.

An actual tuple of independent tangents at local rank \(r_B=ap b0-\Delta\) suffices: interpolate each of its four factor vectors separately from any common structured local center to the independent endpoint, all B,C paths inside their literal local subspaces. At τ=0 preserve center conditions chosen with all outer opens; at τ=1 attain full local column rank. Over K(τ) local tangent columns remain actual global tangent columns and supported in local ambient. Their elementary valuation elimination supplies independent quotient coefficient limits (any orders) beyond central pivots, remaining local-supported. Outer first-order corrections involving local missing-row points are C replacements and still have B always local; B replacement into missing row has B fixed local. Thus the generic local endpoint changes neither outer normal coefficient map nor common initial C graph quotient. All other outer correction columns only outer points. This is precisely why a generic existing boundary theorem suffices rather than a special seed with A/C fixed.

The local independent endpoint for b0=2,3 comes directly from old CP0250 exact near-boundary fixed-rank coverage (same immutable baseline and blob as previous sibling addendum). Base product \(N_B=a^2 b0\), base projective sum \(L_B=2a+b0-3\), local \(r_B=ap b0-\Delta\). For b0=2, \(h=N_B-L_B-r_B=\Delta+1\); for b0=3, h=a+Δ. Since Δ≤a−2 and a≥4, both satisfy 1≤h≤L_B−2 and L_B≥5. Their expected rank is full column by the same positive room computation as section 1. Hence their true independent local tangents are already available, and b=2,3 directly covered at r. For b≥4 choose b0=2 and a derangement of its b−2 outer rows.

To finish global independence, choose global central pivot limits. The local relation-lifts beyond local pivots number \(ap(p-1)b0-\Delta(2p-\Delta-1)\) and are independent in local quotient; each outer row contributes \(ap(p-1)\) relations split into pΔ independent reservoir first-order lifts and the remaining injectively corrected order-two normal lifts as above. A quotient linear dependence first projected to all outer normal rows kills all outer order-two coefficients, then to all outer-label reservoirs kills all outer first-order coefficients, finally the injective local quotient kills local coefficients. Thus the lifts number exactly ℓ and independent. Together with central pivot limits this proves rS independent actual tangent columns over K(τ), yielding generic expected rank r and every smaller rank.

## Remaining obligations

For the strict true floor gate we now have expected true lower rank at every a,b,Δ in stated range; all ranks ≥r0 are full by projected perfect family. The intermediate upper ranks, especially r+1 when Δ≥2, are not claimed. Deleting only Δ−1 marks at the same C offset gives a more favorable outer quotient, but the b0=2 boundary may be subabundant at that rank and cannot simply be treated as a full-rank local endpoint. We do not assert that the upper proof follows from the present lower independence. Δ≥a−1 (empty missing-row A plane), unequal first two axes, arbitrary factor count, and general AOP remain outside scope. 

