# Independent audit of the concurrent multi-triple construction

2026-12-07. Scope: the actual geometric construction and, in particular, the simultaneous independence of the surplus rows. No broad rank scan was used for this review.

Reviewed source: `PROOF.md` at main `0aec31c40f9931b7905f9a422a085c19db2b851d`, Git blob `5447854ed664471ce6670d11c185635e3070a4a4`, SHA256 `f83bc0422442d9a5b5ab55a7d6f9a4919641028307ee32e3a790c908b512e420`. Also read the exact local formulas in `witness.py` and the support layout and reduced-row construction in `verify.py`.

## Verdict

**PASS for the stated actual-corank theorem over characteristic zero.** The private-support argument supplies the joint independence missing from a mere spanning result for an undivided multi-row family. I found no missing geometric hypothesis in the stated range

\[
a=2h+1,\quad 1\le k\le h,\quad \tau=4k-a\ge1,
\quad 10k\le3a-1,\quad q\ge1.
\]

In particular, it supports

\[
\delta=\max\{0,D-\tau q\},\qquad
D=ah^2-k(2a-3),
\]

for the literal three-arm tangent map with \(m=h+2q\) and \(r=aq+k\). This remains a paper proof; neither the modular evidence nor an arithmetic Lean module proves the geometry by itself. The theorem covers the parity \(m\equiv h\pmod2\), and does not itself close the opposite parity or the remaining odd finite ranges.

## 1. The local equations are the actual equations

For a pure point with first vector \(X_j\), head coordinates \((1,\lambda_j),(1,\mu_j)\), and old tails \(u_j,v_j\), its own two long arms give the shifted expression stated in the source. At another pure point, its first arm gives

\[
c_j\,\Delta\lambda\,\Delta\mu
+\Delta\lambda P_j(\Delta v)
+\Delta\mu Q_j(\Delta u)
+F_j(\Delta u,\Delta v)=0.
\]

In the anchor/single-tail layout there are exactly \(2h\) such equations for the \(2h\) coordinates of \(P_j,Q_j\). Distinct head slopes solve them in terms of the single free scalar \(c_j\), for every core tensor \(F\). In particular, for \(j\in I\),

\[
P_j(v_l)=c_j\frac{(\mu_l-\mu_j)(\lambda_0-\lambda_l)}{\lambda_l-\lambda_j}
+\frac{F_j(u_j,v_l)}{\lambda_l-\lambda_j}.
\]

The mixed head derivative in the first head coordinate is
\(-\lambda_jP_j(z)-F_j(u_j,z)\). Thus the inhomogeneous coefficient really is

\[
\frac{(-\lambda_l,1,0,0)}{\lambda_l-\lambda_j}
\]

on \(F_j(u_j,v_l)\), including the shifted-core correction. The analogous \(Q/\mu\) formula is equally exact. These corrections are not being discarded.

The fixed independent mixed lists can be normalized to coordinate triples. Their core first arms kill all \(a\) entries at each marked cell, and their two core long arms kill \(2h-2\) additional entries in its marked first slice. These are distinct coordinate constraints, giving exactly \(k(2a-3)\) and hence the stated dimension \(D\).

## 2. The private parameter spaces really are independent

Write \(w=k-\tau\) and \(b=(\tau+1)/2\). The inequalities are equivalent to the required lending condition:

\[
10k\le3a-1
\iff b\le w.
\]

The \(\tau\) triples and \(w\) quadruples use all \(a\) first indices because \(3\tau+4w=a\). Each active triple uses precisely two private \(I\)-tail columns and two private \(J\)-tail columns. Different active triples use disjoint column sets. The passive quadruples use nonlent columns for their prescribed marked vectors.

The first-vector constraint for each group is a group sum equal to its fixed mark \(x_l\). The tail constraints are sums of one or two private columns equal to the fixed \(y_l,z_l\). These are linear equations on the column entries. Their complete solution space is an affine space, with a product decomposition separating the active groups' row variables.

It contains invertible first and tail bases. Indeed, the prescribed coefficient vectors for the group sums have disjoint supports and are independent; the prescribed image vectors \(x_l\), or \(y_l\), or \(z_l\), are independent too. Extend each prescribed map between their spans to an isomorphism of the full vector spaces. Therefore each basis determinant is a nonzero polynomial on the constrained affine space.

After the slopes are fixed, an active surplus row depends only on its own first group and its own private tail columns. Borrowing a tail column from a passive quadruple does not introduce that quadruple's first vectors into the active row. It can change the passive inhomogeneous equations, but the passive homogeneous four-by-four block is invertible and absorbs those changes. Nor does borrowing opposite tail columns from the same quadruple couple two active rows: they are different vector variables in different private sets.

## 3. The stabilizer argument is local to the private columns

This is the decisive point. Fix an active group and its own marks \(y,z\). If a tensor \(L\in U\otimes V\) has nonzero image in

\[
(U/\langle y\rangle)\otimes(V/\langle z\rangle),
\]

then the linear span of its orbit under \(\mathrm{GL}(U)_y\times\mathrm{GL}(V)_z\) is all of \(U\otimes V\). In bases beginning with \(y,z\), the diagonal torus isolates a nonzero unmarked corner coordinate. Transformations of the unmarked subspaces produce every corner coordinate, and shears toward the fixed first vectors then produce both wings and the radial coordinate.

Here one applies such a transformation **only to the private tail columns of this group**, leaving all other columns fixed. The own prescribed mark sums remain \(y,z\). Every other mark sum uses disjoint columns, so it also remains fixed, and every other active row is unchanged. This is not an unjustified application of a global change of basis while pretending that the other marks stay fixed.

Intermediate columns may fail to form a basis. That causes no gap: the cofactor row, with fixed slopes and prescribed mark coordinates, is a polynomial in the column entries on the whole constrained affine space. Once its relevant minor is proved to be a nonzero polynomial, it can be intersected with the nonempty basis open. There is no need to retain basis invertibility along each intermediate local orbit.

The stated local determinant witnesses give the needed corner. For an anchor triple, \(L_0=0\), and the witness detecting \(L_{i_2}\) is the determinant 104. For an \(I\)-heavy triple, \(L_{i_1}\) has its first tail factor equal to \(y\), so the test tensor killing both mark lines detects \(L_{i_2}-L_{i_1}\) through the determinant \(187/42\). Transposition gives the \(J\)-heavy case. All these minor conditions and the passive quadruple determinant 162 are nonzero rational functions of the global slopes. Their simultaneous satisfaction follows by taking the product of their numerator polynomials and the distinct-slope denominators.

## 4. Separation gives simultaneous row independence here

For the relevant reference index, vary

\[
X_{i_2}\longmapsto X_{i_2}+t v,
\qquad
X_{\mathrm{ref}}\longmapsto X_{\mathrm{ref}}-t v.
\]

This preserves the group's marked first-vector sum. The coefficient of \(t\) in its surplus row evaluated on a core tensor \(F\) is

\[
F(v,L_{i_2}-L_{\mathrm{ref}}).
\]

For every nonzero \(F\), choose \(v\) so that the corresponding bilinear slice is nonzero. The orbit statement above then makes this coefficient nonzero. Consequently each active row family separately separates every nonzero core tensor, and its restrictions span \(S^*\) for every residual core subspace \(S\).

The families have disjoint free parameters. Choose one row nonzero on \(S\), then choose the next nonzero on the kernel of the previous chosen rows, and continue. Earlier rows are unchanged by later choices. This yields \(\min(\tau,\dim S)\) independent rows in one block. The resulting nonzero determinant polynomial can then be intersected with all basis determinants on the same irreducible affine parameter space. This establishes joint independence, rather than inferring it from unrelated generic-rank opens.

Repeating with independently chosen head blocks yields \(\min(\tau q,D)\) independent actual core equations.

## 5. Global reconstruction and the lower bound

The restricted support construction exhibits a nonzero diagonal-head/core minor on the unrestricted actual-factor space with the same fixed marks. Cross-head entries are determined by a separate linear system with homogeneous coefficient an invertible commutator \([L_p,M_s]\). That determinant is not identically zero: take a diagonal matrix with distinct entries and a cyclic shift, which is diagonalizable with distinct eigenvalues in characteristic zero. Their commutator is an invertible weighted cyclic shift.

Thus the diagonal/core minor and every ordered cross-head determinant are nonempty opens in one irreducible unrestricted parameter space. Their finite intersection is nonempty. Mixed marks are supported in the common core, so their long arms use head-core entries and do not reintroduce eliminated cross-head entries.

Finally,

\[
am^2-r(a+2m-2)=D-\tau q.
\]

Each individual tangent space has dimension \(a+2m-2\), so the usual parameter count gives the opposite bound \(\delta\ge\max(0,D-\tau q)\). This proves equality.

For a full-rank instance, a literal maximal Jacobian minor is an integer polynomial of total degree at most \(2am^2\). The product-grid root bound therefore supplies factors in exactly \(\operatorname{Fin}(2am^2+1)\), with the factors fixed before the universal target-tensor quantifier. This conclusion is conditional on the proved full-rank inequality, not on the reduced modular checks alone.

## 6. Scope and evidence accounting

The geometric proof above was checked symbolically from the source equations and parameter dependencies. The root agent separately reported exact rational checks using the original local equations: the two triple gadgets increase rank through 33, 36, 37, while the quadruple gadget increases rank from 44 to 48. Those checks support the local calculations but are not substitutes for the simultaneous-independence proof.

No correction to the theorem statement is required by this review. For a longer exposition, the two useful clarifications are precisely that the stabilizer acts only on private columns, and that basis invertibility is restored by intersecting nonzero polynomial opens on the complete constrained affine space. Both are consistent with the condensed source proof.
