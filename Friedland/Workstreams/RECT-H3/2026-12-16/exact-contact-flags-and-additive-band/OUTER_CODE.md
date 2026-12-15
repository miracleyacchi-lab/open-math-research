# A uniform lower bound for arbitrary full-spark outer codes

**M.** Let \(a\to\infty,\ b/a\to\infty\). Write \(E=ab-r\). Assume \(E/(ab)\) and \(r/(ab)\) are bounded below by positive constants. Let \(\rho\ge1,\ \rho=O(a)\). Take \(r\) general genuine pairs \(x_i,y_i\) and put
\[
 V=(\mathbb C^a\otimes\mathbb C^b)/\langle x_i\otimes y_i\rangle,\qquad
 U_i=(x_i\otimes\mathbb C^b+\langle x_j\otimes y_j\rangle)/\langle x_j\otimes y_j\rangle .
\]
Fix a set \(I\) of \(r-a\) outside labels. Then for **every** full-spark configuration \(\alpha_i\in\mathbb C^\rho,\ i\in I\), even one depending on the pairs, we have
\[
             \dim\sum_{i\in I}\alpha_i\otimes U_i
                         \ge(1-o(1))\,\rho E/6 .                 \tag{1}
\]
The asymptotic estimate is uniform under the fixed bounds. Full spark means every \(\rho\) of the vectors are independent. No claim of independent random outer codes is being made.

## 1. Isotropic normalization survives a radial degeneration

At fixed dimensions put \(N_0=|I|>\rho\). For a full-spark configuration one can change basis by \(G\in\mathrm{GL}_\rho(\mathbb C)\) and rescale its individual columns to unit vectors \(\beta_i\) satisfying
\[
        \sum_{i\in I}\beta_i\beta_i^*=(N_0/\rho)\operatorname{Id}.
\]
Here is an elementary proof. For weights \(u_i\) with \(\sum u_i=0\), minimize
\(\log\det W\), \(W=\sum_i e^{u_i}\alpha_i\alpha_i^*\).
Cauchy–Binet expands the determinant as a sum of positive constants times the exponentials of all \(\rho\)-element subset sums. On the zero-sum unit sphere the largest such sum is strictly positive everywhere (otherwise all subset sums are zero, forcing equal entries) and has a positive minimum. Hence a minimum exists. Differentiation makes \(e^{u_i}\alpha_i^*W^{-1}\alpha_i=\rho/N_0\) for every \(i\), using the trace to determine the multiplier. Take \(\beta_i=\sqrt{N_0/\rho}\,e^{u_i/2}W^{-1/2}\alpha_i\). These operations preserve the rank in (1). Any limit of the unit configurations still satisfies the identity and therefore every subspace containing \(n\) of the vectors has dimension at least \(\rho n/N_0\), by taking the trace after orthogonal projection.

Specialize the \(y_i\) to coordinate vectors, assigning \(a-q_l\) marks to column \(l\) where \(q_l\in\{\lfloor E/b\rfloor,\lceil E/b\rceil\}\) and \(\sum_l q_l=E\). Take all first vectors generic. The radial products remain independent. The resulting \(V\) splits into column quotients \(V_l\) of dimensions \(q_l\), and each \(U_i\) is the direct sum of the projected lines of its first factor outside its own column. At each column the projected first vectors of nonowners are generic in \(V_l\), conditional on the owner vectors. In a rational coordinate chart for the quotient, they may in particular be taken jointly algebraically independent over \(\overline{\mathbb Q}\) for that column. This holds simultaneously in the finitely many columns by choosing the original first factors algebraically independent.

It suffices to bound the rank for all isotropic unit configurations at this specialization. Indeed the bad set of independent radial data admitting some full-spark configuration below a given rank threshold is constructible by the polynomial minor and nonvanishing conditions and projection. If dense, it contains a Zariski open, hence has a sequence converging to our chosen data. Normalize the codes as above and pass to a compact subsequential limit. In a local quotient chart the tested maps are continuous, and the low-rank condition is closed. This would give a bad isotropic limit. No full-spark claim about the limiting columns is necessary.

## 2. Generic first vectors with arbitrary isotropic codes

Fix a column, \(q=q_l\asymp a\), and denote by \(X_i\) the generic projected first vectors of the outside nonowners. Drop the \(O(a)\) owners of this column for this test only. Write \(D=\langle X_i\otimes\beta_i\rangle\subset\mathbb C^q\otimes\mathbb C^\rho\) and \(d=\dim D\le q\rho\). Choose \(d\) of these products forming a basis. The subspace is defined over the algebraic closure of the field generated over \(\overline{\mathbb Q}\) by the first vectors of those basis indices and their \(d\rho\) code entries.

Consider the projective rank-one incidence
\[
 \mathcal X=\{([x],[v])\in\mathbb P^{q-1}\times\mathbb P^{\rho-1}: x\otimes v\in D\}.
\]
Decompose over that algebraically closed field; the components stay irreducible after extending to \(\mathbb C\). Call a component large if its first projection has dimension at least \(q/2\). For each nonbasis index lying only on smaller components, its affine \(X_i\) has transcendence degree at most \(q/2+1\) over the field just specified. Since the \(X_i\)'s jointly have full transcendence degree, the number of such nonbasis indices is at most
\[
                 \frac{d\rho}{q/2-1}=O(a^2).
\]
Indeed condition first on all the basis first vectors, charge at most \(d\rho\) extra transcendence degrees for the codes determining the field, then sum these affine dimension bounds and \(q\) for all unrestricted remaining indices. The \(O(a^2)\) exceptional indices, the \(d=O(a^2)\) basis indices and the omitted owners together are \(o(N_0)\). Thus the span of all second projections of the large components has dimension at least \((1-o(1))\rho\), by the isotropic trace bound.

## 3. A large component costs at least the product dimension divided by three

List the large components in any order, and filter the code space by the successive sums of their second spans. For one component let \(v_0\) be the dimension it adds modulo the preceding code space. If positive, its product span adds at least \(qv_0/6\) to the preceding product span. To see this, project the code factor modulo that preceding space. The first projection has dimension \(h\ge q/2\); at a generic smooth point of the component, \(h\) independent affine first coordinate ratios can be chosen as local analytic coordinates among a full set. This uses characteristic zero and the generic rank theorem. Center the ratios by subtracting constants. The projected second coordinates, with any nonvanishing projective normalization, give \(v_0\) independent scalar analytic germs: a linear relation would vanish on a nonempty analytic open of the irreducible component, hence on the component. The dimension of the projected product span is at least the dimension of these germs together with their products by the \(h\) selected coordinates.

For completeness, eliminate these scalar germs by first monomials in a graded order. Group the distinct monomials by their exponents in the other coordinates. Within each group, homogenize the chosen \(h\) exponents using one extra variable to a common sufficiently large degree. The monomial shadow by the \(h+1\) variables records keeping an exponent or multiplying by a selected variable. By the normalized lex bound in 2026-12-15/all-equality-and-negative-transfer/CONTACT_SHADOW.md (Mermin–Peeva, Theorem 2.18(1)), a group of size at most \(\binom{h+2}{2}\) grows by a factor at least \((h+3)/3\): compute the lex segment in degree two, with larger degrees multiplying it by a common power of the first variable, and use the degree-two weighted count. The size requirement holds since \(v_0\le\rho=O(a)\) and \(h\asymp a\). The groups stay disjoint, proving the stated lower bound. Earlier component products vanish after this quotient, so these gains add. It follows that \(d\ge (1-o(1))q\rho/6\).

The tested space at the coordinate-column specialization is the direct sum of precisely these product spans. Summing with \(\sum_l q_l=E\) and using §1 proves (1). All inputs from earlier manuscripts refer to Friedland/Workstreams/RECT-H3 at fc4491bbedbd05bc0d8fc3bcf819d26e5ab588f9. There is no finite computation or limit assumption about the unknown choice of an actual defect code.
