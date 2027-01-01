# Square arbitrary minimum, negative offset one: two-boundary-seed reduction via a general outer-row isomorphism

Status: mathematical reduction and finite boundary checks (literal finite seeds supplied separately), proposed for independent audit. No Lean claim. The earlier ternary all-rank result is independent. This reduction proves no arbitrary-a boundary theorem by itself: the lower ranks at its finite boundary seeds still have to be supplied for each a (or by a general prior theorem).

## Statement

Fix an integer a≥3, set p=a−1, \(K=p(2a-3)\). For format \((a,a,b,p(b+2a-3)-1)\) put \(r_0=a p b\). It has \(S=a(b+2a-3)-1,\ N=a^2 b c\), and
\[
 r_0S-N=ab,\quad (r_0-1)S-N=1-a(2a-3)<0.
\]
Thus the true ceiling r0 is full by projection of the previous perfect family to the last-factor hyperplane; the true floor is r0−1. We give a general method extending the TRUE lower rank from a finite boundary path to every larger b whose number of additional rows is at least two.

**Sufficient boundary seed.** A size-b0 format, b0≥2, with the missing-mark physical point shape below, one-parameter B/D motion supported in its own b0 rows, generic central rank (or the rank-open containing that generic value), and full lower tangent column rank over K(τ), suffices to prove lower independence at every b≥b0+2, in addition to that seed itself. Two such seeds b0=2,3 therefore give every b≥2 for the chosen fixed a. Literal b=2,3 seed certificates for a=3,4,5 are provided as separate exact modular diagnostics/finite witnesses; subject to their independent verification this proves all b≥2 for these a. Other a are conditional on their corresponding finite seeds (or a suitable general theorem yielding such witnesses, not merely unrelated generic rank without the seed shape).

## 1. Physical shape and central row quotients

Use the D-cell method with a cells c=0,…,p and a-dimensional A. B has b row labels, including a chosen missing row i0. C=U⊕H with U basis \(f_{i,r},1\le r\le p\), H dimension K−1; let \(f_*=f_{i_0,p}\). Use p ordinary A marks per cell-row, except omit exactly (cell0,row i0,mark p). The ordinary C marks are
\[
 w^0_{i,r}=f_{i,r}+h^0_{i,r}\quad(\text{all present}),\qquad
 w^c_{i,r}=f_{i,r}+\gamma^c_{i,r}f_*+h^c_{i,r}\quad(c\ne0,\ (i,r)\ne(i_0,p)),
\qquad w^c_*=f_*+h^c_* .
\]
The A marks in each full row form a hyperplane basis; in missing row cell0 its p−1=a−2 marks form a codimension-two A subspace. All H parameters are actual common H marks. Require every ordinary A-vector on any row to avoid other full-row hyperplanes of its same cell, and every cross-cell vector to avoid each full-row receiving hyperplane. Source normal points also have nonzero projection modulo the source missing-row codimension-two subspace. Standard finite nonzero polynomial arguments give these opens. The boundary seed has independent parameters within this allowed shape.

Exactly as in the ternary negative-one proof, the full cell core span is \(P^c\otimes C+W\otimes W_C^c\) with W=A⊗B. Its core quotient is H in each row. Source cell0 normal rows have one-dimensional W/P row factor and \(C/W_C^0=H\oplus K f_*\) dimension K. In missing row i0 of source, W/P row factor dimension2, and core A/B tangent image against any normal source C mark w has only one line from its A-vector there; thus we have a separate normal-source-mark reservoir
\[
 (A/P_{i_0}^0)/\langle [a_{i,r}^0]\rangle\ \otimes\ \langle w^0_{i,r}\rangle
\]
one direction per normal source mark. Missing-row own points have full two-dimensional row factor. Core quotient also includes the main missing-row \(2\cdot\dim(C/W_C^0)\) block. This rowwise decomposition follows directly from B-axis replacements one row at a time, and own-row full A-axis replacements.

Actual exterior columns at any normal row: p² from the other cells, chosen independent modulo core. Thus source normal residual dimension \(K-p^2=p(p-1)\); each other cell has normal residual dimension \(K-1-p^2=p(p-1)-1\). In missing row non-source exterior count p²−1, and in source missing main quotient exterior count p². Generically independent there too. At source missing row, exterior columns use C vectors in the local \(f_{i0,r}\oplus H\), and have no normal-mark reservoir components. These exterior opens are nonempty: normal rows can take p² independent H-differences into all full receiver quotients (set gamma of that row and h_* zero in the witness); for the source missing row, its p² exterior C images in the six-like dimension K C quotient can be chosen independent since K≥p², with p missing-mark f_*+H vectors and other pure H differences. Non-source missing-row exterior p²−1 can be chosen independent in H with similar differences; each such minor nonzero separately.

The central kernel consists only of same-row ordinary-partner relations in every cell. In full cells p−1 per point; in source normal rows p−1 per point; in source missing row p−2 per present point. Proof: after independent C columns remove the own radial, the A/B projection at a point has intersection \(T_q\cap P^c\) exactly its own row mark span (dimension p, or p−1 for missing source row), since on other normal rows the A direction avoids their hyperplanes, and on the special missing row a source normal mark has nonzero line projection and cannot lie in its codimension-two subspace. Distinct w marks split the remaining core-column quotient. Exterior independence excludes mixed kernel relations. Total central kernel
\[
 a p(p-1)b-2(p-1).
\]
All these descriptions hold equally for a finite boundary subformat and the enlarged one, on their respective generic opens.

## 2. Structured normal rows outside the boundary block

Choose a fixed boundary block of b0 rows containing i0, the missing mark and all local C-coordinate labels f_{i,r} belonging to its rows. All ordinary motions at those marks remain within their boundary B subspace, with H and those C labels. Add \(B=b-b_0\ge2\) outer normal rows. Their B-permutation σ is any derangement of the outer rows, not entering the boundary; inside the boundary its own B path can be arbitrary (not necessarily a derangement). All D motions are in the actual single D factor.

Choose independent A-covectors \(n,m,n'\) (possible a≥3) with the missing source P-line generalized to \(P^0_{i0}=\ker m\cap\ker n'\); its p−1 independent marks span it. Any generic missing codimension-two subspace from a finite boundary seed can be represented by such m,n′ and any extension n. Fix distinct scalars β_c across cells, distinct scalars t_i across outer rows. The outer row normals are
\[
 \pi_i^c=n+t_i n'+\beta_c m .
\]
Choose each row's p A-basis marks in this hyperplane with m and n′ nonzero on each and pairwise distinct ratios \(n'(a_{i,r}^c)/m(a_{i,r}^c)\). These are nonempty opens of its frames. Other-row outsider conditions among outer rows follow from \(t_i\ne t_j\), \(n'(a)\ne0\); cross-cell same-row outsider from β distinct and m nonzero. Exclusions against boundary row hyperplanes and vice versa can be imposed generically: n,t_i,β_c and outer frames free, outer hyperplanes can avoid each fixed boundary mark (for missing source marks m,n′ vanish but choose n nonzero there), and each boundary hyperplane can avoid outer marks if not equal to their chosen outer hyperplane. Conversely the boundary parameters may also vary generically. This is a finite intersection of polynomial opens. The constraint expressing the chosen boundary missing subspace via m,n′ does not restrict the finite seed family: its p−1 independent missing marks span some codimension-two subspace, so choose m,n′ a basis of its annihilator, then independent n. In a parameterization one may choose a dual basis beginning with m,n′,n and choose the boundary missing marks as a basis of their common kernel; every generic missing seed is represented.

For each outer cell c choose a bijection from mark indices r=1,…,p onto receivers e≠c, denoted e(r,c). ALL outer points of that mark index move only into that receiver, with constant rate
\[
 \lambda_{c,e(r,c)}=(\beta_c-\beta_{e(r,c)})^{-1}.
\]
This full p-direction assignment is important; it is not the old a−2 outgoing graph. Common B motion for all outer cell-row marks is \(\beta_c e_{\sigma(i)}\), except source cell0 adds mark-specific \(\delta_{e(r,0)}e_{i0}\). Choose the p scalars δ_e (e=1,…,p) nonzero with sum zero, not all equal. No other outer B motions.

## 3. Outer normal source reservoir and true second-order coefficient map

For each same-row relation r→s at an outer input row i in cell c, write j=σ(i). At any receiver d≠c, its normal row i full hyperplane allows the same actual C/D correction as in the perfect and ternary negative proofs. In the A pattern,
\[
 \theta=\pi_i^d(a_s^c)/\pi_i^d(a_r^c)=m(a_s^c)/m(a_r^c)
\]
is independent of receiver d; \(u=a_s^c-\theta a_r^c\) lies in \(\ker m\cap\ker(n+t_i n')\). Thus
\[
 \kappa=\pi_j^d(u)=(t_j-t_i)n'(u)\ne0
\]
is independent of receiver. Nonzero follows from the distinct n'/m ratios. In the second-order normal-row transfer formula, the B coefficient \(\beta_c-\beta_d\) cancels the assigned D rate exactly: relation s contributes \(+\kappa\) into receiver assigned to r and \(-\kappa\) into receiver assigned to s, and no other receiver component. For fixed donor (c,i,r) its p−1 partner coefficients therefore identify its possible scalar transfer vector \(X_{c,r,d}\) (d≠c) with the entire hyperplane
\[
 \sum_{d\ne c} X_{c,r,d}=0. \tag{D}
\]
This identification is an isomorphism on its partner relation space (independent partner edges).

At source cell0 the first-order normal relation has an additional B difference into the missing-row reservoir label \(w^0_{i,r}\). The relevant missing quotient form is
\(\chi_r=n'-(n'(a_r^0)/m(a_r^0))m\), annihilating both \(P_{i_0}^0\) and \(a_r^0\), hence descends to the one-dimensional reservoir. Its value on the partner a_s equals \(n'(u)\). The first-order transfer coefficient is \((\delta_{e(r,0)}-\delta_{e(s,0)})\chi_r(a_s)\). Translating to the X coordinates from above, it is
\[
 (t_j-t_i)^{-1}\sum_{e=1}^p \delta_e X_{0,r,e}.
\]
Since δ is not constant, this is a nonzero linear form on each outgoing sum-zero hyperplane. Thus p independent first-order reservoir columns per outer row, with disjoint w-label support, are supplied. To study the remaining source-row kernel combinations we impose
\[
 \sum_{e=1}^p\delta_e X_{0,r,e}=0\qquad(1\le r\le p). \tag{B}
\]

For combinations satisfying (B), the leftover first-order B contribution toward missing row lies in \(P^0_{i0}+\langle a_r\rangle\), and is canceled by actual C replacements at the present missing-row points with direction \(w_{i,r}\), and a B replacement by e_i0 at source mark r. These corrections' next coefficients remain in B rows of the boundary block: a B replacement fixes its missing-row direction and C replacements at boundary points have their B moves inside the boundary only. No outer normal row is affected by this correction. First-order D terms at normal input row are canceled by the standard actual D/C corrections (receiver full row i). Extra source B rate terms in the second-order expansion of those corrections go to the missing row and likewise do not affect the normal-row projection. Therefore on the OUTER NORMAL target row j the remaining exact second-order transfer is still the X-weighted actual C quotient image of w^c_{i,r}, with the constraints (D),(B). This holds despite possible other components in boundary rows. Non-source outer same-row relations have no first-order reservoir component and obey (D) only.

## 4. Explicit common H-witness making the whole outer normal-row transfer injective

Fix any one outer input row i and its image j=σ(i) (distinct and both outer). We prove that the linear map of the X variables satisfying (D),(B) to all normal row j receiver cokernels is injective on a nonempty physical parameter open. The witness below uses the SAME shared H marks across receivers, not separately prescribed vectors per receiver.

At target row j choose \(\gamma_{j,r}^c=0\), and at the finite rank witness set each present non-source f_* mark's \(h_*^c=0\). Choose the p² physical target-row H differences \(h^c_{j,r}-h^0_{j,r}\) (c=1,…,p,r=1,…,p) independent, spanning a common subspace \(H_{\rm ext}\subset H\). This is possible since \(\dim H=K-1\ge p^2\). For every non-source receiver, its same-row exterior differences are the differences of these vectors including source0's differences, so they span precisely that same \(H_{\rm ext}\) (their changes of coordinates are invertible per mark r). Source's exterior list has the same span in its \(H\oplus K f_*\) quotient. Set
\[
 F=H/H_{\rm ext},\qquad \dim F=K-1-p^2=p^2-p-1.
\]
The normal receiver quotient at j is F for non-source and \(F\oplus K f_*\) for source0.

At input row i choose \(h^0_{i,r}=0\) projected to F and let \(z_{c,r}\in F\) be the projections of \(h^c_{i,r}\) for c=1,…,p. Define these as the images of a coordinate basis \(E_{r,c}\) of \(K^{p\times p}\) under some surjective map to F, with kernel L of dimension p+1 constructed below. Write z_{0,r}=0. Then all non-source C quotient transfer directions are \(z_{c,r}-z_{d,r}\) in receiver d (since h_*=0); for source receiver0 they are \((z_{c,r},\gamma_{i,r}^c)\) adding the independent f_* component. These are actual choices of H and γ on input row i distinct from target j. h_* zero may violate the local boundary witness but is used only to prove this particular normal determinant nonzero; the shared parameter-space intersection at the end accounts for it.

Define receiver difference-coordinates \(Z_{r,e,c}\) (c=1,…,p) as follows. For receiver e=0, \(Z_{r,0,c}=X_{c,r,0}\). For receiver e>0, let
\[
 Z_{r,e,c}=X_{c,r,e}\ (c\ne e,\ c>0),\qquad
 Z_{r,e,e}=-\sum_{c\ne e}X_{c,r,e}.
\]
Then \(X_{0,r,e}=-\sum_{c=1}^p Z_{r,e,c}\). These invertible transforms express the coefficients of the reference source0 basis differences. Thus if the normal transfer lies in zero for every receiver F quotient, each vector \(Z_e=(Z_{r,e,c})_{r,c}\in L\).

Choose independent vectors \(v_r\in K^p\), r=1,…,p, none proportional to the all-ones vector and none supported in only one coordinate (possible over infinite field with p≥2; generic basis). For each r choose \(w_r\in K^p\) with all coordinates nonzero, total \(W_r=\sum_c w_{r,c}\ne0\), and \(w_r\cdot v_r=0\). These choices exist because the v_r-normal hyperplane is not any coordinate hyperplane nor the sum-zero hyperplane; a finite union of proper hyperplanes cannot cover it. Put \(\widetilde w_r=w_r\odot v_r\) (component-wise product, not proportional to w_r since v_r nonconstant). Let L be the span of p vectors supported in the separate mark-coordinate slices r with vector w_r there, plus the single vector having \(\widetilde w_r\) in every mark slice. These p+1 vectors are independent. Any receiver-kernel vector therefore has
\[
 Z_{r,e,c}=w_{r,c} A_{r,e}+w_{r,c} v_{r,c}B_e
\]
for scalars A_{r,e} per mark/receiver and one common B_e per receiver.

Because \(w_r\cdot v_r=0\), the donor0 coordinates become \(X_{0,r,e}=-W_r A_{r,e}\). For donor c>0 they are \(X_{c,r,e}=w_{r,c}(A_{r,e}+v_{r,c} B_e)\) for e≠c (including e=0). Conditions (D) give
\[
 \sum_{e>0} A_{r,e}=0,\qquad
 A_{r,c}=A_{r,\rm tot}+v_{r,c}(B_{\rm tot}-B_c)\quad(c>0).
\]
Condition (B) and the sum-zero property of δ give
\[
 \sum_{c=1}^p\delta_c v_{r,c}(B_{\rm tot}-B_c)=0\qquad(r=1,\dots,p).
\]
The v_r form a basis and all δ_c are nonzero; hence \(B_c=B_{\rm tot}\) for all c>0. The previous sum condition implies \(A_{r,\rm tot}=0\) (since p≠0), then all A_{r,c}=0 for c>0 and also A_{r,0}=0. If \(B_{\rm tot}=T\), then \(B_0=(1-p)T\) and
\[
 Z_{r,0,c}=(1-p)T\, w_{r,c}v_{r,c}.
\]
This nonzero vector pattern for T≠0 remains to be tested by the source f_* component. Choose the independent \(\gamma^c_{i,r}\) so the linear functional \(\sum_{c,r}\gamma^c_{i,r} Z_{r,0,c}\) is nonzero on that pattern (at least one coefficient is nonzero and p>1). Then the source last coordinate enforces T=0. ALL A,B, and therefore ALL X, vanish. This proves injectivity of the remaining normal-row transfer from (D),(B) using a concrete shared H/γ specialization.

The nonzero determinant or appropriate maximal minor on the physical parameters is now witnessed for this one outer input/target row pair. The H_ext basis, L and γ choices were internal to this witness, not fixed requirements on all other row pairs or the boundary. Under the actual full parameter space they establish a nonzero polynomial open (in quotient basis charts; denominators are exterior rank minors). Each pair i,j uses distinct row variables for its own witness. Finite intersection with all other row-transfer opens, A/outside and reservoir conditions, and boundary seed rank open is valid. In particular h_*^c may be zero at this one H rank witness and generic at the boundary rank witness. They are the same variables in the final common nonempty open, not assumed equal to both specializing values.

## 5. Local boundary lifting and global amplification

Take a finite seed on the b0 boundary rows with missing cell0 mark on its i0, the physical C coordinates consisting of U_basis for JUST those rows plus the same H of dim K−1. Its width is \(p b_0+K-1\), matching the theorem at b0. All its ordinary B movements are confined to the boundary B-subspace. All its C marks and any chosen C-replacement directions stay in the local C-subspace. Consequently every local actual tangent column path at that seed remains supported in actual D×A×B_boundary×C_boundary, and is an actual column or linear combination of columns in the global expanded format.

The global central quotient restricted to this local ambient naturally contains the local central quotient injectively. On boundary normal rows the W/P quotient and C/W quotient agree via restriction (no outer mark can change the C projection of a vector supported on local f-basis and H, since outer U-label coefficients would have to vanish separately). The same holds in the missing row main \(C/W_C^0\) part. In the source missing-row reservoir, the independent C-basis labels of outer source normal points are \(w^0_{i,r}\) with their own distinct outer f_{i,r}; no local C vector has any component on these labels when decomposed modulo H plus f_*. Thus the reservoir part of the local quotient is exactly the corresponding boundary-label summands, separate from all outer reservoir summands. Exterior columns on any boundary row come only from points with that same row label, so the local exterior ranks and quotient directions are unchanged globally. This is a direct consequence of the actual shared H graph-coordinate descriptions and basis labels, not an independence assumption between duplicated H copies.

A seed lower tangent matrix of full column rank over K(τ) gives local corrected relation combinations with independent limits modulo its local central image. For completeness, one can extract these without preselecting their orders via elementary valuation elimination: keep independent limit columns (initial central pivots). Subtract constant linear combinations of these from remaining columns to cancel constant terms, divide the latter by τ, and take more independent limit columns. Repeat on the remaining columns. The operations preserve independence over K(τ) and all columns stay polynomial/analytic at zero. A fixed nonzero maximal minor loses positive valuation at each step if columns remain (constant elementary operations preserve the determinant up to constant, each division lowers its τ-power); the valuation stays nonnegative, so the process terminates. Thus the local coefficient limits span independent columns; those beyond the central pivots give as many independent local quotient images as its central kernel dimension, at perhaps multiple orders. Their support stays local by construction (all operations performed only on local columns). Since the local quotient embeds in the global quotient, these quotient images remain independent globally.

For the global outer rows, the source first-order reservoir directions are p independent per outer row (B-constraint map nonzero per mark in Section 3). For the remaining outer normal relations the corrected second-order normal-row projections are injective by Section 4, on each outer input row into its distinct target σ(i). Their other components may land in the missing-row or other boundary quotients, which do not affect this injection. The local boundary lifts have ZERO projection onto the outer normal-row quotients and the outer-label source reservoirs by the verified local support. Hence a linear dependence among all global lifted quotient images first forces every outer second-order coefficient zero by projection onto outer normal rows, then every outer first-order coefficient zero by projection onto outer reservoir labels, then every boundary coefficient zero by its local quotient independence. Central pivot columns complete the independent set.

Count: each outer row has \(a p(p-1)\) kernel relations (p reservoir first-order and the rest corrected second order). The boundary kernel dimension is \(a p(p-1)b_0-2(p-1)\) by its central ranks. Their sum is the exact global central kernel dimension \(a p(p-1)b-2(p-1)\). Thus the independent lifted quotient vectors just proved, together with global central pivots, give all \((apb-1)S\) independent affine tangent columns at generic τ.

The genericity of local seed ranks and outer conditions is simultaneous. Boundary full tangent rank at some τ and its central rank are nonempty open conditions on its local point/path parameters. We can also parametrize its missing row codimension-two plane by m,n′, then choose outer normals and frames as above; this parameter space is irreducible and includes the original generic boundary seed (choose a basis of its missing-plane annihilator). The outer normal determinant witnesses and outsider conditions are nonzero on this parameter space: the determinant witness may set h_*^e=0 and choose some H values shared with boundary, but nonzero polynomial opens meet the local full-rank open without requiring those specializing values to coincide. H variables and γ are actual shared data. All motion supports, local/outer B rows and the needed basis coordinates are built into this parameterization. There is no assertion that repeating an arbitrary finite seed without perturbation preserves global rank.

Thus the conditional amplification theorem is established. For a fixed a with verified b0=2 and b0=3 seeds, the first seed gives every b≥4 and the two seeds give b=2,3; together with the projected perfect upper, all ranks for that a and every b≥2 follow. The condition b≥2 may include formats whose least dimension is b at b=2; for b≥a it gives the corresponding fixed arbitrary minimum a family. A general proof of the two boundary seeds for every integer a remains the distinct missing obligation for an unrestricted-a negative-one theorem.

