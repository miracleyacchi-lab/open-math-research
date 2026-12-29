# True floor in a uniform very-wide middle strip: signed two-node contact and outer code

Status: mathematical proof for independent audit, not a Lean result. No numerical tangent sweep. It adapts the actual-rank geometry in the pinned prior ceiling proof, not the conclusion at the old critical rank.

**Theorem.** Over the complex numbers let \(a,b,c\) be positive integers with
\[
 a\ge10\,000,\qquad b\ge10^6a,\qquad 7b/4\le c\le3b.
\]
Put \(L=a+b-2,\ N=ab,\ r=\lfloor abc/(L+c)\rfloor,\ E=N-r\). The span of the \(r\) genuine affine Segre tangent spaces has generic dimension \(r(L+c)\). In particular this includes both sides of the balanced approach to \(c=2b\), uniformly in the first dimension and with no congruence restrictions.

All decimal constants below are terminating rationals. The new arithmetic uses this \(r\), without changing to the previous ceiling count or deleting a tangent owner.

## 1. True left nullity and signed contact bound
Write \(\Delta=abc-r(L+c)\), \(\sigma=rL-cE=-\Delta\), \(Q=E/L\). Assume a defect at the true floor. The generic tangent corank is an integer \(\nu\ge\Delta+1\); the actual left relation dimension is
\[
 t'=\nu+\sigma=\nu-\Delta\ge1.
\]
Here “left relation” means a relation between the tangent contributions, not a corank assumption. In affine charts projectivize the first two marks \(x_i,y_i\) and keep the third mark \(z_i\) affine. Put \(R_i=x_i\otimes y_i\), \(W=\langle R_i\rangle^\perp\), \(V=W^*\). The actual tangent map is
\[
 M((u_i,v_i))=\sum_i (dR_i(u_i)\otimes z_i+R_i\otimes v_i),
 \quad \dim U_i^{\rm pair}=L,\quad v_i\in\mathbb C^c.
\]
The \(r\) radial products are independent. Pair derivatives map injectively into \(V\): the other \(r-1\) generic products are independent in the quotient by the \(i\)-th pair tangent since \(r-1\le(a-1)(b-1)\). Denote the annihilator of the pair tangent in \(W\) by \(K_i\).

Let \(T:\mathbb C^c\to W\) be a general nonzero member of the genuine conormal bundle. Its rank \(p\) is maximal on the generic rank open. Set \(P=\operatorname{im}T\), \(F_i=Tz_i\), \(P_i=P\cap K_i\), \(s=\dim P_i\), \(w=p-s\). All these dimensions at a label are common by permutation symmetry. On the pair tangent set \(B_i=P^\perp\cap K_i^\perp\subset V\) and let \(J_i\) be the radical of the Hessian of \(F_i\) restricted to \(B_i\). Set \(m=\dim J_i,\ S=\sum_i J_i,\ H=\dim S,\ Z=S^\perp\subset W\). Then \(m+w\le L\).

The physical contact identities of LIFTS and its common-radical sequel have no sign assumption in this range. Here is their relevant argument. For any conormal \(T'\) at the fixed generic configuration, the rank-\(p\) tangent condition along \(T+\lambda T'\) gives \(T'(\ker T)\subset P\). Thus \(\ker T\otimes P^\perp\) lies in the image of \(M\), using ambient lifts of the pair vectors annihilating \(P\). If a tangent tuple lifts such a tensor (including zero), vary the marks arbitrarily and extend \(T\) on its constant-rank conormal bundle. Its derivative also maps \(\ker T\) into \(P\). Differentiating its pairing with the fixed tuple of tangent coefficients, arbitrary changes of \(z_i\) force \(u_i\in B_i\), then arbitrary changes of the \(i\)-th pair force
\[
 H_{F_i}(u_i,\eta)+(D_i\eta)(Tv_i)=0
\]
for all pair velocities \(\eta\), where \(D_i\) is evaluation of pair derivatives against \(P\). Restricting to \(\eta\in B_i\) gives \(u_i\in J_i\). Projection modulo the radials determines the omitted \(v_i\) uniquely from a relation, by radial independence. It follows that \(t'>0\) implies \(m>0\); also \(\sum_i z_i\otimes J_i\) contains \(\ker T\otimes P^\perp\). Its dimension is \(rm-t'\) and projection along \(T\) gives
\[
 \dim\sum_i F_i\otimes J_i=rm-t'-(c-p)(E-p).
\]

For clarity, the upgrade from \(F_i\) to \(P_i\) in this equation is exact. The complex incidence bundle is smooth over the generic configuration open. Its linearized equations at \(T\) for \(\dot T=\mathcal E\), pair velocities \(\eta_i\), and third velocities \(v_i\), are
\[
 (\mathcal E z)(R_i)+(Tz)(dR_i(\eta_i))=0,\qquad
 (\mathcal E z_i+Tv_i)(dR_i(\cdot))+H_{F_i}(\eta_i,\cdot)=0.
\]
Taking \(\mathcal E=0,\eta_i\in J_i\) at one label, we can solve for \(Tv_i\in P\) because the requested covector kills \(B_i\). The tangent integrates in the genuine bundle. A local section of \(P_i\) differentiated against this movement proves that \(H_G(\eta_i,B_i)=0\) for each \(G\in P_i\). For any map \(A:P\to W/P\) with \(A(F_i)\) annihilating \(J_i\) at every label, lift it to \(\widetilde A:P\to W\), take \(\mathcal E=\widetilde A T\), and solve \(H_{F_i}(\eta_i,\cdot)|_{B_i}=-(\widetilde A F_i)(dR_i(\cdot))|_{B_i}\) for \(\eta_i\in B_i\). Choose \(Tv_i\) to correct the remaining covector. Differentiating the moving \(P_i\) on \(J_i\) gives that \(A(P_i)\) annihilates \(J_i\). This proves \(\sum F_i\otimes J_i=\sum P_i\otimes J_i\) by duality.

If \(p<c\), contraction against a nonzero direction from \(\ker T\) in the containment above gives \(S=P^\perp\), so \(H=E-p\). At \(p=c\) the term \((c-p)(E-p)\) is zero. The dimension of \(\sum P_i\otimes J_i\) is at least \(sH\): choose a basis of \(S\) from the \(J_i\)'s and retain all \(s\) coefficients for each basis vector. In both support cases this gives the **signed** bound
\[
 (c-w)H\le rm-t'=cQm-\bigl(\nu+\sigma(1-m/L)\bigr)<cQm. \tag{1}
\]
The strict inequality follows because \(\nu-\Delta+\Delta m/L\ge1\), not because \(\sigma\) is nonnegative.

We also need the genuine \(Z\). At \(p<c\), \(Z=P\). At \(p=c\), \(s\ge c-L>1\). To see \(\sum_i B_i=S\) in that case, fix a label \(i\), an independent \(G\in P_i\) beside \(F_i\), and any \(x\in Z/P\). Choose \(A:P\to Z/P\) mapping \(F_i\) to zero and \(G\) to \(x\). The preceding tangent realization can use a lift with \(\widetilde A F_i=0\) and \(\eta_i=0\) at this label. Differentiating the moving \(G\in P_i\) while the \(i\)-th pair is stationary shows \(x\) annihilates \(B_i\). This for every label and \(x\) gives \(\sum B_i\subset S\); reverse inclusion is immediate. Thus for both supports
\[
 Z^\perp\cap K_i^\perp=B_i,\qquad \dim Z-\dim(Z\cap K_i)=w .
\]
In particular the true outside equations use the same \(w\), not a derivative rank guessed from an abstract plane.

## 2. Saturated two-node bound
Write \(z_1=\operatorname{rank} T(x_i,-,-)\) at the generic bundle point (not a third mark). Pure second-factored pair derivatives evaluate with this rank on \(P\), so \(w\ge z_1\), \(m\le L-z_1\).

The large width and strip give, with exact rank rounding,
\[
 1\le L/b\le1+10^{-6},\quad .63a<r/b\le.75a,\quad
 r/c>.2499a,\quad 0\le\Delta/b<5,\quad .249a<Q<.364a.
\]
For example \(r/b> a(7/4)/(11/4+10^{-6})-1/b\); \(r/c>a/(4+10^{-6})-1/c\); \(E/b\ge a/4\); and \(Q<4a/11+1/L\). The true format lies in the strict balanced range and \(c>L\).

Set \(J=\lfloor r/(2c)\rfloor\), \(N_1=a+J-1\). Then \(J-1>a/9,\ N_1<1.2a,\ 2J\le N_1+1\). Choose \(J\) disjoint pairs of complex nodes. The polynomials of degree at most \(N_1\) taking equal values in each pair form an \(a\)-dimensional space. Specialize the first marks to its evaluation vectors at \(r\) other distinct parameters, with the second and third marks generic. Projectivized conormal incidence together with all slice-rank upper bounds is proper and dominant, so over this specialization some nonzero polynomial matrix \(M(t)\) has all ranks at the sample times at most \(z_1\). Its value and first derivative satisfy the genuine nodal equations of LINEAR_NODAL §1.

Use the saturated factors of LINEAR_NODAL §2: \(M(t)=U(t)V(t)\) of normal rank \(k>0\), with \(U\) a leading-coefficient independent basis of the polynomial module in the rational column span obeying all second-factor sample constraints. Each column degree \(d_j\ge\lfloor r/b\rfloor\), each corresponding row has allowance \(N_1-d_j\ge\lfloor r/c\rfloor\). Write \(e=\sum d_j\), \(u=b-k\). Then \(e/k\ge r/b-u/k\) and \(e/k\ge r/b-1\). The normal minor argument gives \(k-z_1\le N_1 k/r<2\). The independent row-factor sample equations hold even at rank-drop points: divide \(M(t)z_i\) by \(t-t_i\), using the **literal** first-arm derivative equation \(y_i^{\mathsf t}M'(t_i)z_i=0\), then use uniqueness in the saturated module. \(U\) is full rank at nonsample nodes by the same division argument. Both sides have free evaluations at the \(2J\) nodes because their allowances are at least \(2J\).

Here is the full finite count, with the count of owners at the true floor. The factor coefficient space has dimension \(k(ac+Jc+b)-(c-b)e\). At a node pair whose common product rank is \(k-\ell\), impose both V rank conditions, costing \(2\ell(c-k+\ell)\); equality of the products then costs \((k-\ell)(b+c-k+\ell)\). The multiplication maps onto the rank stratum and their fibers in each rank type have constant dimension by left and right changes of basis. The sum is at least \(k(b+c-k)\), independently over the \(J\) pairs. The independent second and third sample variables cost at least \(2k(r-N_1)\) in the incidence, since a normal \(k\)-minor has degree at most \(kN_1\) and bounds the total sample rank loss. This is a joint sample-and-factor incidence count. The polynomial basis gauge, after ordering \(d_j\), consists of the invertible degree-bounded triangular-block matrices with entry allowance \(d_j-d_i\), negative allowance zero. It is free on full rational rank \(U\) and has dimension \(\sum_{i,j}(d_j-d_i+1)_+\ge k^2\). A further nonzero scalar dimension belongs to a nonzero product over fixed samples. Thus for a stratum dominating the generic samples
\[
 (J-1)u<ac-2r-(c-b)e/k+2N_1.
\]
The correct signed identity is
\[
 ac-2r=(a-2)r/b+(c-b)r/b-\sigma/b .
\]
Here \(-\sigma/b=\Delta/b<5\), rather than a droppable nonpositive term. Consequently
\[
 (J-1)u< .75a^2+(c-b)(r/b-e/k)+2.4a+5.
\]
First use \(r/b-e/k\le1,\ c-b\le2b\). Then
\[
 u/b<6.75\,10^{-6}+18/a+21.6/b+45/(ab)<.002.
\]
Next use \(r/b-e/k\le u/k\). Since \(J-1-(c-b)/k>a/9-2/.998>a/10\), we obtain \(u<7.5a+24+50/a<7.51a\). Therefore
\[
 m\le L-z_1<a+u<9a . \tag{2}
\]

## 3. Actual outside upper rank
Since \(c/(c-L)<2.334\), (1) implies \(H<2.334\,Qm\). Set \(\rho=20m\), so \(\rho<180a\) and \(H+\rho<am\) by \(Q<.364a,\ a\ge10\,000\). Use \(a\) selected labels and distribute \(H+\rho\) actual \(J_i\) directions as equally as possible (each quota is at most \(m<b-a\)). Their ambient tangents can be selected independent modulo the selected radials. To verify this, for a selected \(i\) choose a general subspace of \(J_i\) of the prescribed dimension. The projected second velocities have dimension at most that quota. The images of all other second marks span the quotient by these velocities and the own mark. The rank of any chosen \(a-1\) of those images is common by permutation symmetry fixing \(i\), on simultaneous constant-rank opens for all subsets; hence it is the full \(a-1\), since the quotient dimension is at least \(a-1\). This property is checked on the relative frame bundle for \(i\) alone and pulled back to the common choices. Project a putative lifted relation to the quotient by the selected second marks, using that the selected first marks are a basis. Every second velocity in the relation is then projectively zero. Independence of the selected second marks forces every first velocity to be radial. This proves the asserted lift independence and does not require the second projection to be injective.

Retain a basis of the projected list in \(S\) and \(\rho\) more entries; the retained list, of length \(D_*\le H+\rho\), has scalar nullity exactly \(\rho\). On its scalar relation space \(\Lambda\), express the unique actual radial lift by coefficient functionals \(\alpha_i\in\Lambda^*\). The outside coefficients span \(\Lambda^*\) by the independence modulo selected radials. The outside labels are exchangeable on the irreducible constant-rank choice family, so every \(\rho\)-subset outside is simultaneously independent on a nonempty open. (One may select ordered frames first and retain the first basis on a minors open; the tests on projected lists preserve outside symmetry.) It is essential that these are actual coefficients, not an independent assignment of outer codes.

For a map \(F:\Lambda^*\to Z\), the conditions that the images of the retained list's coordinate functionals lie in the corresponding \(Z\cap K_i\) cost at most \(D_*w\). The genuine MOVING_RADIAL derivative, varying an outside pair only, forces each outside \(F(\alpha_i)\) into its own \(Z\cap K_i\). The physical pure second arms \(U_i=(x_i\otimes\mathbb C^b+\langle R_j\rangle)/\langle R_j\rangle\) are among those conditions. Lifting the bound modulo \(S\) back to \(V\) costs at most \(\rho H\). Therefore
\[
 \frac{\dim\sum_{\rm outside}\alpha_i\otimes U_i}{\rho E}
 \le\frac{(H+\rho)w+\rho H}{\rho E}
 \le\frac{2.334}{20}+\frac{1}{.249a}+\frac{2.334\cdot9a}{b}
 <.12 . \tag{3}
\]
The motion used here is legitimate on the smooth generic bundle over the full configuration base. No assumption on independent distribution of the \(J_i\)'s or of any outside coefficients enters.

## 4. Actual outside lower rank for the same data
Use the finite OUTER_CODE construction, as in EFFECTIVE_FIRST_10000 §5, with sharpened strip constants. Normalize the full-spark code by complex invertible row basis and individual column scalings to unit vectors with frame operator \((N_0/\rho)\operatorname{Id}\), \(N_0=r-a>.62ab\). This is proved by minimizing the log determinant of the weighted frame operator on the zero-sum log-weight hyperplane: Cauchy–Binet and full spark give coercivity, and the stationarity equation gives equal leverage. All changes preserve (3). Every limit of such normalized codes has the exact same frame operator and unit norms, so the span of any fraction \(\lambda\) of its labeled vectors has dimension at least \(\lambda\rho\).

Degenerate the second marks to coordinate columns with \(a-q_l\) owners, \(q_l\in\{\lfloor E/b\rfloor,\lceil E/b\rceil\}\), \(\sum_lq_l=E\), and keep the first vectors generic. This is an allowed degeneration even for a code depending on all marks: the bad original pairs form a constructible projection of clipped-rank and full-spark conditions. If dense they contain an open approaching the coordinate model. Compactness of normalized frames gives a limiting code satisfying the rank bound because the quotient has a constant-dimensional chart and ranks cannot increase in the limit. No full-spark limit is stipulated. The radial products in the coordinate model remain independent, and its quotient \(V\) is the direct sum of columns of dimensions \(q_l\); in column \(l\), exact outside arm contributions are \(X_i\otimes\alpha_i\) for nonowners, with \(X_i\) the projected first vectors. At each column these \(X_i\) are generic conditional on its owners, jointly of full transcendence degree in a rational quotient chart. One generic choice of original first vectors works for each of the finitely many columns.

Write \(q'=q_l>.24a,\ q'\le a\) and let \(d_l\) be one column's product rank. Suppose \(d_l<.12q'\rho\). Choose a product basis, and over the algebraic closure of the field generated by its \(X_i\)'s and code entries, decompose the projective rank-one intersection of the product span. A component is large if its first projection has dimension at least \(3q'/4\). After conditioning on the basis first vectors, the field of basis code entries costs at most \(d_l\rho\) transcendence degrees. Any nonbasis label on small components only imposes a deficit of at least \(q'/4-1\) on the transcendence degree of its affine \(X_i\) over that field. Thus the number of indices not on a large component, including omitted owners and all basis indices, is at most
\[
 a+d_l+\frac{d_l\rho}{q'/4-1}
 <a+.12a\rho+.482\rho^2<15639 a^2<.03N_0.
\]
The numerical ratio \(q'/(q'/4-1)<4.01\) follows from \(q'>.24a\ge2400\). Hence the second spans of large components together reach dimension at least \(.97\rho\) by the frame trace bound.

For one large component, with \(h\ge3q'/4\) independent first affine coordinate ratios, take the second projection modulo the preceding components' code spans. The dimension \(v\) that this adds is the dimension of a space of independent analytic germs at a general smooth point: linear relations of those germs extend over the irreducible component. The projected product span contains the germ span and its products by the \(h\) local coordinates. Select distinct leading monomials and group by exponents in the unused coordinates. Homogenize each group with one extra variable. A group has at most \(v\le\rho<180a\le \binom{h+3}{3}\) members since \(h>.18a\) and \(a\ge10\,000\). The normalized lex shadow bound of CONTACT_SHADOW compares to the same size initial lex set in degree three, padded in higher degrees by a common power of the first variable. Its shadow has size at least \((h+4)/4\) times the group size: in degree three weight an edge multiplying by variable \(j\) by its resulting \(j\)-th exponent. Each source has total weight \(h+4\); each degree-four target has incoming weight at most \(4\). Thus the new product directions number at least \(3q'v/16\). Projecting successively modulo the preceding code spans gives independent gains. This gives \(d_l\ge .97\rho\cdot3q'/16>.12q'\rho\), a contradiction. So every column has \(d_l\ge.12q_l\rho\), and their direct sum contradicts (3). This proves the theorem.

## 5. Exact integration and frozen dependencies
For the previously audited large-axis long-third lower union, the only candidate triples at \(a\ge100\,000\) and \(b>a^3/65\) have
\[
 2b\le c<2b+\lceil256b/a\rceil .
\]
There \(b>a^3/65>10^6a\) and \(7b/4\le c\le3b\); the additional canonical negative and slab tests need not even be invoked. Thus if this signed strip is accepted, the union proves the true floor for every strict \(L<c<(a-1)(b-1)\) at \(a\ge100\,000\), all aspect ratios. Pairing with the independently accepted strict short lower and actual diagonal ranks gives true lower for every strict \(4\le a\le b<c<(a-1)(b-1)\) with \(a\ge100\,000\). The prior upper rank remains a separate labelled paper input, not a new proof in this note. No largest-square claim from this union.

Prior paper F10: Friedland/Workstreams/RECT-H3/2026-12-16/inclusive-boundary-and-narrower-box/EFFECTIVE_FIRST_10000.md at e4a9da0519249347ba7059daf27d2121e06b2634, blob 0f6beda608035f4d84aa1212d958aa2d8d78944b, §§4–5. Earlier EFFECTIVE_FIRST.md of effective-finite-box at c069511981b6d07b9545068d843f1fb0402af816, blob 151c33cc3179f9050b47d4125417695160b88974, §3.3. All of the following paths share the prefix Friedland/Workstreams/RECT-H3/:

- 2026-12-15/uniform-high-rank-contact/LIFTS.md and PROOF.md at fc4491bbedbd05bc0d8fc3bcf819d26e5ab588f9, blobs aea23f39e3ed8129a6999582df92b0e5ab9a6f14, 5d0a8fe4574c7d449a8cd71b9898666892559eee. CONTACT_REFINEMENTS.md of non-equality-routing-and-bounded-obstructions at that ref, blob c8dd8e3d1f0d482fab253bf9bdd0e76808cc32a8, full-support enlargement proof. The pertinent parts of their movement geometry are restated for true sign in §1; none of their subsequent ceiling-specific rank inequalities is used.
- 2026-12-16/fixed-axis-and-finite-exception-reduction/LINEAR_NODAL.md at c069511981b6d07b9545068d843f1fb0402af816, blob bb1a237c8e8953486b73cbf3d6b17b2ddfcff86d, finite §§1–2 only. Its opening asymptotic ceiling statement is not used; the proper specialization, saturated modules and nonzero minors hold for the true \(r\) as detailed above.
- 2026-12-15/first-layer-half-square-and-cut-lattices/MOVING_RADIAL.md at d6821a71cef472c5a9c4ca1e2e92311cf0ad2d69, blob 5c81b86a4e47576937e610d70b77b7064bc6f5fc; only its unrestricted actual derivative correction, not its enhanced test's narrow arithmetic window. 2026-12-16/exact-contact-flags-and-additive-band/GOLDEN_RATIO.md and OUTER_CODE.md at c069511981b6d07b9545068d843f1fb0402af816, blobs 3b3659f558be04682a82a0fe213dc4a544d210e2 and a222be9e654dd2d3395a6ff259981e397f6b4f70. We con