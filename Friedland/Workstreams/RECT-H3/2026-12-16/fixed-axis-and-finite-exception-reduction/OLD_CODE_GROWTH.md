# Long selections and multiplicative growth of the old radial code

**M.** In a strict long format $c>L$, write $r=R$, $B=b-1$, $A=a-1$, $E=ab-r$, $L=A+B$, and use the genuine generic-defect spaces $S=\sum_i J_i,\ H=\dim S,\ Z=S^\perp,\ Z_i=Z\cap K_i,\ w=\dim Z-\dim Z_i$ as in CONTACT_FLAG.md. Put
$$
        u=\left\lfloor\frac{E-b}{a-1}\right\rfloor .
$$
Each genuine defect obeys the following necessary condition. For every positive integer $\rho$ such that
$$
 H+\rho\le\lfloor b/2\rfloor,\qquad 2\rho\le r-H-\rho ,
$$
let $n$ be the smallest positive integer with $\binom{n+a-1}{a-1}\ge2\rho$. Then
$$
  \boxed{\quad \rho B+u\rho\bigl(2^{1/n}-1\bigr)
             \ \le\ (H+\rho)w+\rho H .\quad}                       \tag{1}
$$
In particular for fixed $a\ge4$ and fixed $\eta>0$, along any sequence of defective formats with $b\to\infty$ and $E/b\ge1+\eta$,
$$
       H=\Omega_{a,\eta}\left(b^{(a-2)/(a-1)}\right).              \tag{2}
$$
When also $c/b\ge1+\epsilon$ for some fixed $\epsilon>0$, the same conclusion holds for $m=\dim J_i$, with a constant depending also on $\epsilon$. This eliminates bounded and moderately growing contacts in a bounded-first-axis regime. It does not assume that a scalar layout exists.

All earlier manuscript names here refer to Friedland/Workstreams/RECT-H3 at commit d6821a71cef472c5a9c4ca1e2e92311cf0ad2d69. We use 2026-12-16/affine-fiber-and-split-global-ranks/{CONTACT_FLAG,STATIONARY_FOURIER}.md, 2026-12-15/uniform-high-rank-contact/LIFTS.md and 2026-12-15/first-layer-half-square-and-cut-lattices/MOVING_RADIAL.md. The argument uses only genuine generic moving spaces.

## 1. Many selected labels even beyond the first dimension

There is a contact direction with nonzero first velocity at every label. Indeed a true nonzero tangent dependence exists since the tangent corank $\nu>0$ gives left nullity $\nu+\sigma>0$. Its projected pair velocities belong to the $J_i$ by LIFTS. STATIONARY_FOURIER rules out all first velocities vanishing, and symmetry gives the assertion for every label at the general point.

Select $k$ labels with $2(k-1)<b$ and choose one generic such contact direction at each. Write their lifts
$$
                X_i=v_i\otimes y_i+x_i\otimes u_i,\quad
                v_i\notin\langle x_i\rangle,\qquad R_i=x_i\otimes y_i .
$$
These $X_i$ are independent modulo the **selected** radials. To see this, for a given selected $i$ fix just the other $k-1$ selected indices and directions. Their second marks and second velocities span a subspace of dimension at most $2(k-1)$. The mark $y_i$ lies outside this subspace: membership has the same generic truth value for every index outside those $k-1$, by permutation symmetry on the irreducible parameter bundle including the $k-1$ choices, and all outside marks span the second axis since $r-k+1\ge b$. This remains true on adjoining the remaining generic direction at $i$; impose the finitely many assertions together. In a relation project the second axis modulo this subspace and the first modulo $x_i$. Only the multiple of the nonzero projected $v_i\otimes y_i$ survives. Thus its coefficient is zero, as required. This does not require the $x_i$ of the selected labels to be independent.

Apply this with $k=H+\rho$. Keep a basis of the projected list in $V=(\mathbb C^a\otimes\mathbb C^b)/\langle R_i:1\le i\le r\rangle$ and $\rho$ more selected vectors. Its rank $h$ is at most $H$ because the projections lie in $S$. In a basis of its scalar relations write
$$
     \sum_{i\ {\rm kept}} A_{ie}X_i=\sum_{j=1}^r C_{je}R_j,\qquad 1\le e\le\rho .
$$
By the selected independence the outside coefficient matrix, on indices $j$ outside the initial $k$, has rank $\rho$. Its rows $\alpha_j=(C_{je})_e$ are full spark: all $\rho$-row subsets have the same generic rank by permutations fixing the selected labels. The retained subset depends only on a basis choice from the projected selected list and can be fixed on a dense open; the minors' ranks do not depend on the scalar-relation basis.

For a linear map $F:\mathbb C^\rho\to Z$, requiring $F((A_{ie})_e)\in Z_i$ on the kept list costs at most $(h+\rho)w$ conditions. The moving-subspace correction applied to the resulting tensor identities gives $F(\alpha_j)\in Z_j$ at all outside labels. On dualizing and passing from $V/S$ back to $V$, with $U_j\subset V$ the projected pure second arm at $j$, we obtain
$$
       \dim\sum_{j\ {\rm outside}}\alpha_j\otimes U_j
                        \le (h+\rho)w+\rho H .                     \tag{3}
$$

## 2. A lower bound uniform over all full-spark lists

We prove the left side of (1) is a lower bound on the left side of (3) for generic marks and **any** full-spark coefficient list on the $N=r-k$ outside labels, assuming $N\ge2\rho$. Specialize the second marks to coordinate columns: leave $u$ columns empty and distribute the remaining $r$ marks with at most $a-1$ per column, possible since $r\le(a-1)(b-u)$. Choose generic first marks on the chart with first coordinate one. Radials are independent and the pure second arms have dimension $B$ here: each nonowner column gives one nonzero projection, and the own column gives zero.

To justify the specialization even for coefficients depending on all marks, assume a lower rank holds generically and approach the chosen specialization through points of the dense constructible bad locus. Normalize the $N$ coefficient rows by a common linear isomorphism and individual nonzero scalars so their unit vectors have sum of orthogonal projectors $(N/\rho)I$. This follows by minimizing $\log\det\sum_j e^{t_j}\alpha_j\alpha_j^*$ on $\sum t_j=0$. Full spark and Cauchy–Binet give coercivity, since the largest sum on a $\rho$-subset is strictly positive on the unit sphere of this hyperplane, and at a minimum differentiation gives equal leverage; apply the inverse square root of the resulting positive definite matrix and rescale. None of these transformations changes the rank. Pass to a convergent subsequence of the unit rows. The limit may not be full spark but satisfies the same projector identity, so any $M$ rows span at least $\rho M/N$ dimensions. Rank at the limit cannot exceed the ranks being approached. This proves it is enough to work with every such balanced limiting list. The special first marks are chosen before taking this limit.

The sum at the specialization is direct across columns. In each column ignore all its owners. The spans of the remaining $\alpha_j$ are a lower bound on its contribution, by contracting projected first marks against one functional nonzero on the finitely many relevant projections. If $N_\ell$ is the number of outside owners of that column, this gives $\rho(1-N_\ell/N)$. Summed over the columns it gives exactly $\rho B$ as a lower bound. We now improve the bound on each empty column.

Let $V_0\subset\mathbb C^N$ be the row space of the matrix with columns $\alpha_j$, and let $T_1,\ldots,T_{a-1}$ be the diagonal matrices of affine first-mark coordinates on the outside labels. Write $\mathcal T=\operatorname{span}(I,T_1,\ldots,T_{a-1})$, with operations on subspaces denoting linear span of products. The contribution of any empty column is exactly $\dim\mathcal T V_0$. Choose $0\ne W_0\subset V_0$ minimizing $d=\dim\mathcal T W_0/\dim W_0$. Then
$$
                       \dim\mathcal T^n W_0\le d^n\dim W_0 .
$$
For completeness, if $\mathcal D$ is spanned by any finite list of invertible diagonal monomials in the $T_i$, add these monomials one by one. When adding $D$, let $W'\subset W_0$ consist of $w$ with $Dw$ already in the preceding $\mathcal D W_0$. The increase in $\dim\mathcal D W_0$ is $\dim W_0-\dim W'$. By commutativity the increase in $\dim\mathcal T\mathcal D W_0$ is at most $\dim\mathcal T W_0-\dim\mathcal T W'\le d(\dim W_0-\dim W')$. Sum and iterate with successive monomial spaces. The first marks are generic, so every diagonal monomial used is invertible.

A general $w\in W_0$ has support at least $N\dim W_0/\rho$: the columns at coordinates identically zero on $W_0$ lie in a subspace of dimension $\rho-\dim W_0$, and the balanced-list estimate applies. The evaluation matrix of all monomials of degree at most $n$ on the generic affine first marks has all subsets of up to $\binom{n+a-1}{a-1}$ evaluation vectors independent. Indeed the affine evaluation vectors span the dual polynomial space, and a basis selection followed by finite intersection of the rank opens gives the assertion. Consequently
$$
  \dim\mathcal T^n W_0\ \ge\ \dim\mathcal T^n w
        \ \ge\ \min\left(\frac{N\dim W_0}{\rho},\binom{n+a-1}{a-1}\right)
        \ \ge\ 2\dim W_0 .
$$
Thus $d\ge2^{1/n}$. Since $V_0$ was available in the minimization, each empty column improves its bound from $\rho$ to at least $\rho\,2^{1/n}$. This proves (1).

## 3. Consequence for bounded first dimension

If $H>b/8$ there is nothing to prove in (2). Otherwise take $\rho=\lfloor b/4\rfloor$, allowed for large $b$ by $r>ab/2$. We have $w\le L=B+a-1$, $u=\Omega_{a,\eta}(b)$, $n=O_a(b^{1/(a-1)})$. Therefore
$$
   u\rho(\log 2)/n\ \le\ H(L+\rho)+\rho(a-1) ,
$$
which gives (2). Finally $(c-w)H\le rm-\nu-\sigma$ by the contact flag, so if $c/b\ge1+\epsilon$ we have $c-w\ge\epsilon b-O_a(1)$ and $r\le ab$, yielding the stated bound for $m$. The large-contact branch and the limit $E/b\to1$ are not excluded by this argument.
