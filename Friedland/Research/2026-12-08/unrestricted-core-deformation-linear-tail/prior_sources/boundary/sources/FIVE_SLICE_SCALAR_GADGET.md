# Actual nu=3 Schur-family span for every first dimension a=1 modulo 4

2026-12-07 JST. This is a uniform paper proof with one fixed exact 16-by-15 rational matrix certificate. It uses actual shared mixed factors and the inherited extended-core reconstruction. It does not infer an arbitrary-dimensional conclusion from a finite parameter scan. No literature-priority claim or Lean acceptance is asserted.

## 1. The theorem and its precise significance

For any integer u>=2 put

\[
a=4u+1,\qquad h=2u+1,\qquad k=3u+1,
\qquad \nu=2h-a+2=3.
\]

Use k mixed points in the common h-by-h core, with the same actual mixed factors in every width-two head block. Allow an arbitrary pure first-factor basis in each block. Then

\[
4k-3a=1,
\qquad
Z=a(h^2-k)-2k(h-1)=16u^3-4u^2-3u.
\tag{1}
\]

**Theorem.** For mixed factors in a nonempty unrestricted open, the family of actual one-block Schur rows spans the dual of the fixed Z-dimensional core conormal K. For every number q>=1 of independent actual head blocks, the exact generic full conormal dimension is

\[
\boxed{[Z-q]_+.}
\tag{2}
\]

All pure first bases, heads, tails, mixed factors, radial equations, and core-tail corrections are actual factors of the original tangent construction. Cross-head reconstruction is retained.

For

\[
m=h+2q,\qquad r=aq+k,
\]

the parameter slack is exactly q-Z. Thus the original literal tangent map has the expected dimension for every q, and full span at the critical expected count for every q>=Z. Its first full width is

\[
h+2Z=32u^3-8u^2-4u+1
=\frac{a(a-2)^2-(a-2)}2=M_{\rm odd}(a).
\tag{3}
\]

The endpoint (3) is already covered by the old odd-grid theorem. This result supplies an actual fixed-core row-family proof, and completes that structural statement for the other congruence class of odd a. It is not a claim of a newly enlarged critical-rank tail. The original assigned target still needs a uniform proof of its pre-tail critical seeds.

## 2. Dimension-preserving marks in three hyperplanes

Fix nonzero covectors alpha, beta, chi in the three core factors. Restrict every mixed factor by

\[
x_l\in\ker\alpha,\quad
 y_l\in\ker\beta,\quad
 z_l\in\ker\chi.
\tag{4}
\]

The restricted parameter space is irreducible. Independent mixed first vectors exist because k=3u+1<=a-1=4u.

For each marked product p_l=y_l tensor z_l, let T_l be its full h-square matrix tangent. The quotient of ker(beta) tensor ker(chi) by its intersection with T_l is

\[
(\ker\beta/\langle y_l\rangle)
\otimes(\ker\chi/\langle z_l\rangle),
\]

of dimension (h-2)^2=(2u-1)^2. The other k-1=3u generic product images can be independent because

\[
(2u-1)^2-3u=4u^2-7u+1=(u-2)(4u+1)+3>0.
\]

For each fixed label, distinct product-basis images exhibit a nonzero minor. All finitely many such conditions coexist on the same irreducible restricted space. Thus the marked products are independent and their span L meets every T_l only in the radial line.

After the mixed first arms, each scalar core has dimension h^2-k. Every mixed core long-arm contribution has dimension 2h-2 modulo the first arms. Independent first vectors make these contributions a direct sum, giving exactly Z in (1). The restricted family has therefore retained the unrestricted generic core dimension. No independence of the k long-factor vectors is assumed; in fact k>h.

## 3. The actual pure-block interpolation

Write s=2u, so a=2s+1 and h=s+1. In each core factor use s-1 reserved coordinates, a star coordinate, and an extra coordinate E. Choose distinct positive pure head nodes t_i, with second heads t_i^2, and tails

\[
Z_i=(t_i^3,t_i^4,\ldots,t_i^{s+1};\ t_i;\ 0),
\]

\[
Y_i=(t_i^{s+1},t_i^{s+2},\ldots,t_i^{2s-1};\ t_i^3;\ 0).
\tag{5}
\]

The inherited actual radial equations solve all reserved strip and corner variables. Their homogeneous free variables in each first slice are

\[
v_i=p_i(\mathrm{star}),\quad p_i(E),\quad q_i(E),
\qquad q_i(\mathrm{star})=t_i^{-3}v_i.
\tag{6}
\]

The three-variable count is the actual nu=3 extended-core reduction, not a newly introduced independent row model.

Partition the pure first-coordinate slices into one group of five and u-1 groups of four. Every four-group uses the existing three-point homogeneous gadget: one star mark with first vector equal to the sum of its four slices, and two E marks pairing its slices. It kills all twelve homogeneous free variables in that group, without surplus rows.

The five-group below uses four mixed points and kills all fifteen homogeneous variables with one surplus row. The total number of marks is 4+3(u-1)=3u+1=k, and the entire head block has exactly one surplus row.

## 4. A fixed small integer five-slice certificate

Give the five-group nodes t=(1,2,3,4,5). Its four mixed first vectors are the rows of X, and its mixed long vectors have star/E coordinates given by the rows of Y and Z:

\[
X=\begin{pmatrix}
0&0&1&2&3\\
-1&2&0&0&1\\
1&-1&0&1&1\\
-1&2&2&1&4
\end{pmatrix},
\quad
Y=\begin{pmatrix}0&1\\1&2\\0&1\\1&-1\end{pmatrix},
\quad
Z=\begin{pmatrix}1&0\\0&1\\1&2\\0&1\end{pmatrix}.
\tag{7}
\]

Let alpha take values (1,1,1,1,-1) on this group and zero elsewhere. Then X alpha=0. Every other mixed first vector is supported on a four-group and also annihilates alpha. Let beta select the Y reserved coordinate with exponent s+1 and let chi select the Z reserved coordinate with exponent 4. All mixed long factors are supported on star/E, so they annihilate beta and chi. Thus (7) lies in the same restricted family (4).

For one mixed label j, the four actual homogeneous head rows on the fifteen variables v_i,p_i(E),q_i(E) are

\[
(x_{ji}z_{j0})_i\ \big|\ (x_{ji}z_{j1})_i\ \big|\ 0,
\]

\[
(t_i x_{ji}z_{j0})_i\ \big|\ (t_i x_{ji}z_{j1})_i\ \big|\ 0,
\]

\[
(t_i^{-3}x_{ji}y_{j0})_i\ \big|\ 0\ \big|\ (x_{ji}y_{j1})_i,
\]

\[
(t_i^{-1}x_{ji}y_{j0})_i\ \big|\ 0\ \big|\ (t_i^2x_{ji}y_{j1})_i.
\tag{8}
\]

Multiply its first five columns by t_i^3, producing an integer matrix H of shape 16 by 15. Deleting its zero-based row 0 gives the exact determinant

\[
\boxed{-42\,859\,404\,288=-2^{10}3^4\cdot516727\ne0.}
\tag{9}
\]

Therefore the homogeneous map is injective over the rationals and over C. The column rescalings are all nonzero and do not change its left kernel.

In four consecutive groups of four entries, an exact integer left-null vector lambda is

\[
\begin{pmatrix}
4133816&-3955704&-912705552&124611616\\
-250762473&96447105&72084996&-35326694\\
-57868263&19289421&285476768&-136623020\\
115736526&-38578842&-97804224&22467080
\end{pmatrix}.
\tag{10}
\]

Reading this matrix row by row gives lambda H=0. Equations (7)–(10) are independently reconstructed and checked by `verify_small_gadget.py` using exact rational/integer arithmetic, with the determinant, left-kernel product, and X alpha all checked directly. This is a fixed-size certificate, not a scan over a.

## 5. A detector nonzero for every s>=4

Take the core tensor F_0=alpha tensor beta tensor chi. It annihilates every mixed core arm. The actual divided-difference computation gives

\[
q_i(\mathrm{star})=t_i^{-3}v_i+\alpha_i t_i^s.
\tag{11}
\]

The polynomial degree is s+3<=2s-1 because s>=4; hence no reduction outside the interpolation domain is used. The E tails in (5) are zero. The ordinary core-tail corrections in the four mixed head equations vanish for F_0 because beta and chi annihilate the marked star/E vectors. They have not been removed from the general equations.

The actual inhomogeneous column at mixed label j has first two entries zero and last two entries

\[
y_{j0}\sum_i x_{ji}\alpha_i t_i^s,
\qquad
y_{j0}\sum_i x_{ji}\alpha_i t_i^{s+2}.
\]

Pairing this column with -lambda/2 gives the exact Schur value

\[
\begin{aligned}
P_s={}&-19\,289\,421
+77\,157\,684\,2^s
-104\,399\,496\,3^s\\
&-130\,834\,528\,4^s
+522\,204\,375\,5^s.
\end{aligned}
\tag{12}
\]

This is uniformly nonzero. At s=4,

\[
522\,204\,375\cdot5^4=326\,377\,734\,375,
\]

whereas the sum of the absolute values of all other terms is

\[
43\,203\,810\,709.
\]

The strict margin is 283,173,923,666. After dividing by 5^s, every competing ratio (i/5)^s for i<5 is nonincreasing in s. Therefore

\[
\boxed{P_s>0\quad\text{for every integer }s\ge4.}
\tag{13}
\]

In particular this covers every s=2u with u>=2, without any finite list of exceptional exponents. Thus the homogeneous strip map is injective and its one actual Schur row detects F_0 for every first dimension in the theorem.

## 6. Restricted perturbation and the invariant common kernel

The displayed factors may have special or repeated products. The full homogeneous minor and the nonzero detector evaluation are polynomial nonvanishing conditions after the inherited denominators are cleared. They coexist with the exact-core-dimension and independent-first-factor opens of Section 2 on the same irreducible restricted mark/pure parameter space.

Fix marks from this intersection. The tensor F_0 remains in their core conormal K. Let N be the intersection of the kernels of all actual one-block Schur rows on the intrinsic rank open. This is the condition of admitting a conormal completion for every admissible actual pure block, independent of a chosen elimination chart.

The invertible maps fixing ker(alpha), ker(beta), ker(chi) pointwise fix all marked factors. They preserve the full pure-block family because pure first bases are unrestricted and long-factor core changes extend by the identity on the heads. Transport of conormal completions therefore makes N invariant.

For completeness, if a nonzero invariant tensor F has a nonzero contraction along v in ker(alpha), the shear g(x)=x+alpha(x)v gives

\[
(g^*-I)F=\alpha\otimes F(v,-,-)\ne0.
\]

If every such contraction vanishes, F already has an alpha factor because the quotient by ker(alpha) is one-dimensional. Repeating in the other two factors shows that every nonzero invariant N contains alpha tensor beta tensor chi. The detector in Section 5 rules this out. Therefore N=0 and the actual row family spans K*.

The same restricted-open method is essential here: an unrestricted perturbation before forming the invariant kernel need not preserve F_0 in K. After a finite rank witness has been obtained, its nonzero polynomial minor does extend to a nonempty open in the unrestricted marked-factor space. The restricted family need not itself be dense.

## 7. Exact stack rank and original tangent reconstruction

Each block contributes exactly one Schur row. Family span lets us choose independent rows successively from separate blocks while keeping the same mixed points, until dimension Z. Thus a q-block stack has generic rank min(q,Z). The opposite bound is immediate from its q rows and Z columns.

The actual cross-head commutator determinants are finitely many nonzero opens on the same irreducible product of independent pure-block parameters. They coexist with the stack minor and the radial/strip minors. Consequently the full original conormal, after all mixed core arms and actual cross-head reconstruction, has dimension exactly [Z-q]+. This proves (2).

The identity

\[
(aq+k)(a+2(h+2q)-2)-a(h+2q)^2=q-Z
\]

is exact. For q>=Z its slack is nonnegative and less than the denominator 4q+8u+1, so r=aq+k is the exact ceiling R_a(m). The original nonzero-maximal-minor/product-grid argument gives fixed factors in `Fin(2am^2+1)`.

For q<Z this statement gives the expected subcritical tangent dimension at r=aq+k. It does not assert that r is the critical expected rank. For application to the ordered assigned square target one also retains m>=a.

## 8. What this changes in the uniform research problem

Together with the previously audited a=3 modulo 4 theorem, this establishes the actual nu=3 one-block family-span statement for **every odd a>=9**, with h=(a+1)/2 and k=ceil(3a/4). It avoids the invalid assumption that k independent long-factor vectors exist when k>h.

For a=1 modulo 4 the surplus is one, so family span gives the optimal generic stack rank immediately. During this same continuation, the separate Borel six-plane reduction and independently reconstructed uniform nu=3 gadget also establish optimal rank min(3q,Z) for a=4u+3 with u>=3; see THREE_ROW_BOREL_INDEPENDENT_AUDIT.md. The a=11 family retains its separate earlier closure. Thus the simultaneous three-row statement in that range is no longer an open dependency. The remaining substantive target is the still-unbounded pre-tail critical region. The present gamma=1 argument remains a separate structural proof and is not required if the older odd-grid tail is used at the parity-switch boundary.

No critical seed is deleted merely because a subcritical map has its expected dimension. The exact parity seed theorem and the exact width-one ceiling gates remain unchanged. This is a uniform structural advance, not a proof of all odd squares or the original Friedland conjecture.
