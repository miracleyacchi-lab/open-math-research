# Adjacent first factor sizes, negative offset one: (a−1,a,b,(a−1)(b+2a−4)−1) all ranks

Status: proposed mathematical result, independent audit requested. No Lean claim. This extends the actual perfect four-factor row relay to a distinct non-square family on its negative-one side. It reuses the global boundary amplification and local arbitrary interpolation mechanisms from the two sibling negative-one square sources, but proves a new outer normal map; the square donor sum-zero algebra is not applicable.

## 1. Exact scope and rank arithmetic

Let a≥3, p=a−1, d=p, b≥2. Put 
\[
 K=p(d+a-3)=2p(p-1),\quad c=p b+K-1=p(b+2a-4)-1,\quad r_0=dpb=p^2b.
\]
The ambient is N=dabc and the affine per-point tangent dimension is S=d+a+b+c−3=a(b+d+a−3)−1. Then
\[
 r_0S-N=db,\quad N-(r_0-1)S=S-db=(a-d)b+a(d+a-3)-1=b+a(2a-4)-1>0.
\]
Thus true lower r0−1 and upper r0. The known arbitrary first-two-factor actual perfect theorem covers this d=p=a−1 because d≥a−1, so its projection along a one-dimensional kernel in C proves full ambient rank at r0. We prove the true lower independent. By subset/superset monotonicity these give all ranks.

We work with actual D,A,B,C of dimensions d,a,b,c over characteristic zero. All rank opens below are in one physical point/motion parameter space.

## 2. Initial configuration and exact central quotient

Use the sibling negative-one square shape, changing D-cell number from a to d=p. Source is cell0, the other cells e=1,…,p−1. Each cell-row has p independent ordinary A marks, except omit mark p in source row i0, leaving a−2=p−1 marks there; they span a codimension-two plane P_i0^0. The other row mark spans are hyperplanes. Set
\[
 C=U\oplus H,\ \ U=\langle f_{i,r}:1\le r\le p\rangle,\quad \dim H=K-1,
 \qquad f_*=f_{i0,p}.
\]
The source C marks are \(w^0_{i,r}=f_{i,r}+h^0_{i,r}\) for all present marks. For c′≠0, use \(w^{c'}_{i,r}=f_{i,r}+\gamma^{c'}_{i,r}f_*+h^{c'}_{i,r}\) for labels other than f_*, and \(w^{c'}_*=f_*+h^{c'}_*\). The missingmark shape is exactly as in square proof; all H marks belong to the same literal H. Initial D,B vectors are E_c′,e_i.

Impose the same ordinary A normal-row outsider opens (within each cell's different-row hyperplanes and each same-row cross-cell full receiving hyperplane), and source normal A marks nonzero modulo P_i0^0. These are separately nonempty on independent A mark coordinates; the local graph C parameters are independent. By actual one-factor replacement and rowwise decomposition, the full-cell core image is \(P^c\otimes C+W\otimes W_C^c\), W=A⊗B. For source0, there is the usual core main quotient of dimension K per normal row and 2K in missing row, and one reservoir line for each normal source mark:
\[
 [(A/P^0_{i0})/\langle [a^0_{i,r}]\rangle]\otimes \langle w^0_{i,r}\rangle .
\]
Its separate C label is the independent mark \(w^0_{i,r}\), not a normal quotient coordinate. Non-source full core main quotient is H per row. Exterior columns at every normal target row are p(d−1)=p(p−1) in each cell, source and non-source, and at missing row there are p(p−1) in source0 and p(p−1)−1 in each non-source. Impose their exact independence modulo core. These are nonempty opens by the earlier H-difference witnesses: at a normal row, choose p(p−1) independent actual H differences from the source0 baseline, making all lists independent; at missing row source0, the p(p−1) projected exterior C vectors in its K-dimensional C/W_C^0 can be chosen independent (the f_* marks have actual f_*+H, remaining differences pure H after setting γ=0), and other missing-row lists choose p(p−1)−1 independent in H. No exterior on the missing source row uses a C label belonging to any normal source mark, hence reservoirs untouched. These witness specializations may differ; each is a nonzero minor on the common parameter space.

The exact central kernel consists only of ordinary same-row partner relations. Each full or normal cell-row contributes p(p−1), each source missing row contributes (p−1)(p−2). It follows from the independent C marks, exact A/B tangent intersection with row hyperplane basis as in the sibling proof, and exterior independence. Its total dimension is \(d p(p-1)b-2(p-1)\), so the central actual rank is \((r_0-1)S-[dp(p-1)b-2(p-1)]\).

At a normal row, after exterior, every non-source cell's receiver quotient has dimension
\[
 F_{\dim}= (K-1)-p(d-1)=p(p-1)-1,
\]
while source0 has dimension F_dim+1. We now give the true outer normal second-order injection using the missing-source reservoir.

## 3. Outer motion and actual relation coefficients

Take a boundary row block containing i0 with b0≥2 rows and a derangement σ of its complementary set of at least two outer rows. Local points are allowed any paths in the literal local B,C subspaces, as in the sibling interpolation addendum. In every outer row i of each cell c′ choose distinct scalars β_c′ across cells. The common B motion for c′ is \(e_i+\tau\beta_{c'}e_j\), j=σ(i), except source0 adds mark-specific \(\tau\delta_{i,r}e_{i0}\). The δ may be chosen per outer row and are independent parameters.

For each donor cell c′ biject its marks 1,…,p−1 onto its d−1 other receiver cells, use rate \(1/(\beta_{c'}-\beta_e)\) into the assigned receiver for each such mark, and zero D-motion for mark p. Thus mark p is the affine-simplex origin and other mark rates its standard axes with nonzero scalar. All A and C factors of outer points are fixed. In source0, use mark r=e for receiver e.

For each outer same-row relation r→s in donor c′, set
\[
 \theta^e_{r,s}=\pi_i^e(a_s^{c'})/\pi_i^e(a_r^{c'}),\quad 
 \kappa^e_{r,s}=\pi_j^e(a_s^{c'}-\theta^e_{r,s}a_r^{c'}),
\]
for any receiver e≠c′, with same row i and target j. The actual D first-order term on row i is killed by the exterior radial and a true C-replacement at each receiver row i mark, as in the sibling proof. The exact correction at order two on the outer normal row j gives scalar times actual projected C mark:
\[
 X_{c',r,e}=\sum_{s\ne r}\alpha_{c',r,s}\,(\lambda_{r,e}-\lambda_{s,e})(\beta_{c'}-\beta_e)\,\kappa^e_{r,s},
\]
with coefficients α of the same-row partner relations. Source reservoir component of first derivative in its own label r is proportional to
\[
 \sum_{s\ne r}\alpha_{0,r,s}(\delta_{i,r}-\delta_{i,s})\chi_r(a_s^0),
\]
where \(\chi_r\) is a nonzero form annihilating the source missing-row plane and source mark a_r^0. If the reservoir component vanishes, the first derivative on missing row can be canceled by actual C replacement at local missing-row points and B replacement into e_i0 at donor outer mark. These exact corrections have only boundary B support for all τ, even when local A,C,D move; no second-order outer normal projection changes. All other corrections are outer-only. Corrections on original outer row i from D motion at the same row die in its central quotient (own C mark or already present exterior column); the only projected normal derivative is on j=σ(i). These details are the sibling true physical second-order transfer proof; the proof does not require d=a, only the full receiver normal row and actual B,D motions.

For fixed c′ and r, the transfer coefficient map from its p−1 partner variables to the whole \((d-1)=(p-1)\)-dimensional tuple \(X_{c',r,e}\) is generically an isomorphism; unlike the square case, it has no donor sum relation. To see it, use the mark assignment: if e is assigned to mark k≠r, its equation is \(-\alpha_{c',r,k}\kappa^e_{r,k}\) (only that s=k contributes). If r<p, one remaining receiver e assigned to r gives the sum \(\sum_{s\ne r}\alpha_{c',r,s}\kappa^e_{r,s}\); the last unknown α_{c′,r,p} is determined when its coefficient is nonzero. If r=p, all equations are already diagonal. Each needed \(\kappa\) is generically nonzero on the independent outer A row frame parameters (source donor pair independent; receiver i outsider and receiver j≠i normal independent, choose it nonzero on the nonzero projected direction). Thus all transfer maps are jointly invertible on a nonempty open.

The first-order reservoir linear form for each source normal mark is generically nonzero on its p−1-dimensional relation space: choose a partner whose projection modulo P_i0^0 is not a multiple of its own (possible independently), and choose different δ. Each image is a distinct label reservoir line. They provide p independent first-order directions per outer row, and after imposing their p independent linear equations, examine the remaining second-order map below.

## 4. Shared physical H witness: normal receiver kernels all one-dimensional

Fix one outer input i and distinct outer target j=σ(i). At target j set its γ coordinates zero and, only for this witness, all non-source \(h_*^{e}=0\). Choose independent actual H differences \(h^e_{j,r}-h^0_{j,r}\) for e=1,…,p−1 and r=1,…,p. Their span H_ext has dimension p(p−1); all receivers' exterior lists are invertibly related differences of these same vectors. Then the common F=H/H_ext has the above dimension p(p−1)−1. Non-source normal quotients are F, source quotient F⊕K f_*.

At input i choose \(h^0_{i,r}=0\) projected to F, and define \(z_{e,r}\) for other cells as images of coordinate basis vectors of \(K^{p\times(p-1)}\) under a surjection to F with one-dimensional kernel spanned by an array \(w=(w_{r,e})\). Choose every \(W_r=\sum_{e>0}w_{r,e}\ne0\), e.g. every array entry 1. Set \(z_{0,r}=0\). These can be realized by actual shared H marks. Thus the F part of each receiving normal transfer is
\[
 \sum_{c'\ne e,r} X_{c',r,e}(z_{c',r}-z_{e,r}).
\]
For receiver0, put \(Z_{r,0,c'}=X_{c',r,0}\) for c′>0. For receiver e>0, put \(Z_{r,e,c'}=X_{c',r,e}\) for c′>0,c′≠e, and \(Z_{r,e,e}=-\sum_{c'\ne e} X_{c',r,e}\). Then \(X_{0,r,e}=-\sum_{c'>0}Z_{r,e,c'}\). These are invertible changes of its receiver coordinates. Zero F projection for any receiver means \(Z_e=w B_e\) with one scalar B_e (each e=0,…,p−1). In particular all source donor coordinates are
\[
 X_{0,r,e}=-W_r B_e\quad(e>0).
\]

The remaining source f_* projection is \(\sum_{r,c'>0}\gamma^{c'}_{i,r} Z_{r,0,c'}\); once B_e=0 for e>0, choose at least one γ to evaluate nonzero on w so the source coefficient forces B_0=0. We prove that the source reservoir constraints kill all B_e for e>0.

## 5. Reservoir coefficient witness forcing every non-source B_e=0

No special A pattern is needed globally. For this single pair i,j determinant witness, choose independent covectors m,n′ annihilating the missing source plane \(P^0_{i0}=\ker m\cap\ker n'\). Choose a source normal row-i hyperplane not containing the whole missing plane, with m,n′ restrictions independent; pick a basis of p source marks \(a_1,\dots,a_p\) in this hyperplane with \(m(a_r)=1,\ n'(a_r)=x_r\), where \(x_p=0\) and x vector on r<p is nonzero. Such a basis exists: choose a_p with m=1,n′=0, and p−1 independent differences in the kernel of m within the hyperplane, a p−1-dimensional space with nonzero n′; an invertible basis can send the n′ functional to any prescribed nonzero coordinate vector \((x_1,\dots,x_{p-1})\). The m=1 condition then implies independence of all p marks. Choose δ_r=x_r. For source receiver row-i outsiders, take every non-source receiver normal with restriction to this source hyperplane proportional to m, e.g. \(\pi_i^e=\pi_i^0+\eta_e m\) for nonzero distinct η_e. Consequently \(\theta^e_{r,s}=1\) for its source donor. For each non-source e, choose its independent row-j normal covector with values \(f_e(r)=0\) if r=e and 1 otherwise on these source basis marks. This is possible because they are independent; its value on a complementary A direction is free. In this witness the source \(\kappa^e_{r,s}=f_e(s)-f_e(r)\). In particular every coefficient needed to invert the source transfer map in Section 3 is nonzero.

Write \(Y_{r,s}=\alpha_{0,r,s}\); cancellation of β by the fixed rates gives precisely
\[
 X_{0,r,e}=Y_{r,e}\ \text{if }r\ne e,\qquad
 X_{0,r,r}=\sum_{s\ne r}Y_{r,s}\ \text{if }r<p.
\]
Indeed for r≠e only s=e contributes, with both the D rate and f_e differences negative, and for r=e every s≠r contributes with both positive. For r<p, \(Y_{r,p}=X_{0,r,r}-\sum_{e\ne r,\ e>0}X_{0,r,e}\).

The actual source missing-row reservoir form is \(\chi_r=n'-x_r m\), giving coefficient \((\delta_r-\delta_s)\chi_r(a_s)=- (x_r-x_s)^2=:g_{r,s}\). Its zero condition for r<p, substituting the expression of Y, is
\[
 0=g_{r,p}X_{0,r,r}+\sum_{e\ne r,\ e>0}(g_{r,e}-g_{r,p})X_{0,r,e}.
\]
Insert \(X_{0,r,e}=-W_r B_e\), divide by nonzero −W_r. The p−1 equations in B_e, e>0, have matrix
\[
 M_{r,r}=-x_r^2,\quad M_{r,e}=2 x_r x_e-x_e^2\ (e\ne r).
\]
Choose all x_r=1 for r<p when n=p−1≠2. Then M=J_n−2I_n, eigenvalues n−2 and −2, so invertible (n=1 also). For n=2 choose x=(1,2); matrix has diagonal −1,−4 and off-diagonal 0,3; determinant 4. Thus the first p−1 reservoir equations already force all B_e=0 for e>0. No requirement that all δ differ pairwise is needed; every individual reservoir form is nonzero at this witness due to its partner p (or for r=p any r>0). The remaining reservoir equation for r=p is allowed and does not hurt injection. The f_* linear functional kills the last B_0. Therefore all Z and X zero, proving injectivity of the normal coefficient map on the source reservoir kernel.

The displayed primal A witness is for nonvanishing of the source-reservoir test on abstract X coordinates, not a simultaneous assignment of every unrelated generic A open. More explicitly, on the open where the source transfer is invertible, solve its partner coefficients linearly as functions of X. The determinant of the first p−1 reservoir equations restricted to the F-kernel is then a rational function of physical H/γ and A/δ parameters. The witness above evaluates it nonzero. Non-source transfer is also invertible on its own nonempty open; no source-specialized A witness is required to satisfy all those coefficients at once. Joint nonempty product of all these opens follows on the single irreducible physical frame parameter space. The missing-plane condition in the witness imposes no restriction on it: select its annihilator m,n′ freely for one witness, and express its p−1 marks as a basis in their common kernel. For A all source/non-source same-row outsider conditions and the central exact rank, use the usual separate nonzero polynomials. This justifies combining the source witness with those opens, including local center conditions and all other outer row pairs. The H-ext and h_*=0 specialization similarly only witnesses the pair rank. It is not imposed at the final common generic center.

## 6. Actual local boundary full-rank input and global completion

As in the square interpolation lemma, the local quotient maps injectively into the global central quotient by actual row/C-label support. It has zero projection onto outer normal receiver row quotients and outer-label source reservoirs, and its actual local replacement columns using local B,C factors stay in the literal local tensor for all τ. This argument is unchanged for d=p: it relies on the graph C-label basis, exterior list supported by the row itself and missing-source reservoirs supported on separate labels, not number of D cells. Choose a center in the joint open above and interpolate arbitrary actual local D,A,B,C factor vectors to a fully independent local endpoint. Boundary A and C need not be fixed; the only correction columns involving local points are C replacements at missing row and keep B in the local subspace, so all their derivatives vanish on outer normal rows. Local valuation elimination gives independent local quotient limits of any order, supported there. The normal second-order and then first-order reservoir projections prove joint independence by triangularity, exactly as in the sibling addendum. The number of local and outer relation lifts sums to the exact central kernel dimension, so with central pivots yields true full tangent columns at rank r0−1.

It remains to supply the local independent endpoint for b0=2, and the final whole format b=3 if needed. Use CP0250 exact near-boundary theorem (baseline 4eea452d770d5cd52fc29847ee5d939fe6123307, Checkpoints/0250/AOP-NearBoundary-AllLayers-Actual-Critical-Coverage.md, blob597f8ff7b400b3b3311c6583bd0f24ce68994592). In base dimensions (d=p,a=p+1,b0), N_B=p(p+1)b0, L_B=2p+b0−2 and last C_dim=p(b0+2p−2)−1, r_B=p²b0−1. For b0=2, h=N_B−L_B−r_B=1; for b0=3, h=p. If p≥3, both have L_B≥5 and 1≤h≤L_B−2. If p=2, b0=3 still L_B=5, h=2≤3. The sole small format p=2,b0=2 has L_B=4 just outside CP0250. Supply its exact actual rank 7 with literal independent tangent witness in format (2,3,2,7), affine S=11, N=84, 77 independent columns; see endpoint.json and modular replay. This actual witness lifts to char zero by integer minor nonzero mod prime. No restricted central shape is required at endpoint. Thus for every a≥3 the b0=2 local independent endpoint exists, and b=3 is independently covered. For all b≥4 use b0=2 and derangement of b−2 outer labels.

The result is an arbitrary adjacent-first-factor-size family at exact negative offset−1, not arbitrary negative shifts nor a general AOP theorem. Its proof is conditional only on the verified historical CP0250 and perfect row relay and on the independent audit of the new algebra and reused boundary amplification, not on unproved numeric extrapolation.

