# Multiplicative growth across different genuine columns

**M.** This strengthens the single-column growth method. The first inequality below is for an arbitrary full-spark list and a moving plane in the exact incidence of TORUS §1. The second allows an independent use of the genuine unprojected estimate when a moving-plane charge is cheaper. Neither requires genericity of any unknown code or plane.

Let $N,\rho,S,H,P_*,q=\lfloor E/b\rfloor$ be as in TORUS, with $N\ge2\rho$, $q\ge1$. In particular $I$ is a fixed outside set of $N$ labels; in the application $N=r-a$, $P_*=(H+\rho)w$, and (3) of TORUS must hold. Choose positive integers $n\le b$ and $g\le n$, and positive block dimensions $t_1,\ldots,t_g$ and multiplicities $n_1,\ldots,n_g$ with
$$
  t_j\le q,\quad \sum t_j\le a,\qquad \sum n_j=n.
$$
Set
$$
 \pi=\frac{b(b-1)\cdots(b-n+1)}{b^n},\qquad
 B_*=\prod_{j=1}^g\binom{t_j+n_j-1}{n_j},\qquad
 \gamma=\pi\left(1-\frac H b\sum_j\frac{n_j}{t_j}\right),
 \qquad A_*=n\left(a+\frac{(q+1)H}{b}\right).
$$
Then the following are necessary for (1) of TORUS.

1. **Moving quotient.** If $\gamma>0,\ d>0,\ d^n\rho<\gamma\min(B_*,N)$, then
$$
         d\left(1-\frac{\pi A_*}{\gamma\min(B_*,N)-d^n\rho}\right)
                            \le \frac{P_*}{b\rho}.              \tag{M}
$$
2. **Before the moving quotient.** If $d>0,\ d^n\rho<\pi\min(B_*,N)$, then
$$
         d\left(1-\frac{na}{N-d^n\rho/\pi}\right)
                            \le \frac{P_*}{b\rho}+\frac H b .   \tag{A}
$$
Comparison with the table in TORUS_HIGH is not required: these are separate tests.

## 1. The same minimizing subcode at every step

Use exactly the two limits in TORUS §2. After balancing the radial owners there are $b$ column quotients $V_j$ of dimensions $q_j\in\{q,q+1\}$, and $S=\bigoplus_jS_j$ with $h_j=\dim S_j$, $\sum_j h_j=H$. These statements are only about the surviving closed rank incidence, not preservation of a contact space in a nongeneric configuration. The $\alpha_i$ on $I$ are unit vectors with sum of projectors $(N/\rho)I_\rho$; full spark at this limit is neither needed nor assumed. Write
$$
 C=\bigl\{(\ell(\alpha_i))_{i\in I}\,:\,\ell\in(\mathbb C^\rho)^*\bigr\}
             \subset\mathbb C^I .
$$
It has dimension $\rho$. For every $W\subset C$ of dimension $v$, a general word in $W$ has support (number of nonzero entries) at least $Nv/\rho$ by the trace bound.

For column $j$ let $L_j\subset(\mathbb C^a)^*$ be the linear forms vanishing on its first owner vectors. It has dimension $q_j$. For (M) take $L'_j\subset L_j$ annihilating also $S_j$, of codimension $h_j$ in $L_j$. For (A) take $L'_j=L_j$. Denote by $\mathcal D_j$ the linear space of diagonal matrices with entries $(f(x_i))_{i\in I}$, $f\in L'_j$. In particular each entry at a label owning column $j$ is zero. No coordinate is divided out and invertibility is not needed. Transposing the product matrix gives
$$
 \dim\mathcal D_j C
    =\dim\langle\alpha_i\otimes (x_i\bmod L_j^{\prime\perp}):i\in I\rangle .
$$
By the direct column splitting the sum of these dimensions is at most $P_*$ in (M), and at most $P_*+\rho H$ in (A), since removing the final quotient costs no more than the dimension of its kernel.

Choose **once** a subspace $W\subset C$, allowing zero, minimizing
$$
             b^{-1}\sum_j\dim\mathcal D_j W-d\dim W .
$$
Write $v=\dim W$. For $W'\subset W$ this gives
$$
 b^{-1}\sum_j(\dim\mathcal D_j W-\dim\mathcal D_j W')
                                      \le d(v-\dim W').
$$
For any linear space $\mathcal E$ of diagonal matrices this implies
$$
             b^{-1}\sum_j\dim\mathcal D_j\mathcal E W
                                     \le d\dim\mathcal E W.     \tag{5}
$$
Indeed add a spanning list of $\mathcal E$ one matrix $A$ at a time. For the previous span $\mathcal E_0$ put $W'=\{w\in W:Aw\in\mathcal E_0 W\}$. The increase on the right before multiplying by $d$ is $v-\dim W'$. For a fixed $j$ the increase on the left before averaging is at most $\dim\mathcal D_j W-\dim\mathcal D_j W'$, because $A\mathcal D_j W'\subset \mathcal D_j\mathcal E_0 W$ by commutativity. Summing these increments proves (5), including when some diagonal entries vanish.

Take $J_1,\ldots,J_n$ independently and uniformly from the $b$ columns. At step $u$ condition on the first $u-1$ indices and use (5) with $\mathcal E$ the span of their products, or the scalar identity at step one. Thus
$$
 \mathbb E\,\dim \mathcal D_{J_1}\cdots\mathcal D_{J_n}W\le d^n v .       \tag{6}
$$
There is no change of minimizer between steps and no independence assumption on the geometric column data.

## 2. Product forms at distinct columns

Condition now on a tuple of **distinct** columns, whose probability is exactly $\pi$. On repeated tuples use only the nonnegative lower bound zero. Divide the ordered positions into consecutive blocks of the prescribed sizes $n_s$, and let $s(i)$ be the block of position $i$. For fixed distinct columns $j_1,\ldots,j_n$, their owner sets are disjoint. At the prescribed generic first marks the spaces $L_{j_i}$ are therefore independent generic planes of the specified dimensions: each is determined by its own list of independent owner marks. Conditional on the union of those owner marks the remaining first vectors are still generic. There are only finitely many ordered tuples and all subsequent generic properties are required at once on the prescribed first vectors **before** any balancing limit.

Write $h_i'=h_{j_i}$ for (M), zero for (A). For every choice of the codimension-$h'_i$ subspaces $L'_{j_i}\subset L_{j_i}$, even if correlated with other data, the dimension $B'$ of the space of polynomial products $L'_{j_1}\cdots L'_{j_n}$ in the symmetric algebra is at least
$$
     B'\ge B_*\left(1-\sum_{i=1}^n\frac{h'_i}{t_{s(i)}}\right)_+ .        \tag{7}
$$

Here is the uniformity proof. For prescribed parent dimensions the set of parent planes admitting some cuts with product rank below an integer threshold is closed: a rank minor condition on the product of flag varieties, projected by a proper map. We need only exhibit one system of parent planes for which all cuts meet the asserted lower bound. Choose disjoint coordinate spaces of dimensions $t_s$, one per block, and take the parent at position $i$ to contain its block space. Such extensions exist since $q_{j_i}\ge t_{s(i)}$. Restricting any cut to its block space loses at most $h'_i$ dimensions. Within each block simultaneously degenerate these restricted spaces to coordinate subspaces by one diagonal group with distinct weights on the coordinate axes, using the *same* action on all factors. Polynomial product rank cannot increase in that limit. For a uniform degree-$n_s$ monomial in the block, order its factors by a uniform permutation of the $n_s$ places. At each position the coordinate is uniform among the $t_s$ variables by symmetry. Taking the product over blocks and the union bound, the probability every slot is in its allowed coordinate list is at least $1-\sum_i h'_i/t_{s(i)}$. Every successful monomial lies in the product of the restricted spaces, and distinct monomials are independent. This proves (7) for the witness, hence for general parent planes with all cuts permitted. The case of (A) in particular has $B'\ge B_*$.

For any $s_0$ chosen nonowner first marks (meaning outside the union of the tuple's owners), the evaluation rank of these products is at least
$$
                 \min\left(B',\ s_0-\sum_i h'_i(q_{j_i}-h'_i)\right).      \tag{8}
$$
Indeed fix the owners. For fixed cuts and rank $v'<B'$ choose $v'$ basis evaluations within the subset. Every other mark must annihilate a nonzero polynomial in this space, chosen after fixing the cuts and the basis marks. This costs at least one dimension per remaining mark. The cuts cost at most the sum of the Grassmannian dimensions displayed in (8). Stratify by product dimension and ranks before the count and take the finite union over subsets and bases. This proves (8) for generic marks without assuming any independence of the cuts. In (A) this is just independent generic evaluation up to the smaller dimension.

## 3. Lower bounds and comparison

Use a general word of the fixed $W$ in (6), whose support is at least $Nv/\rho$. At most $na$ labels of this support belong to the union of the chosen owners. On the remaining support its diagonal multiplication by all products has dimension equal to the evaluation rank there. Thus if $B_{\rm tuple}^\circ=1-\sum_i h'_i/t_{s(i)}$ denotes the bracket of (7) for the tuple, (7) and (8) give the lower bound
$$
 (B_{\rm tuple}^\circ)_+\min(B_*,Nv/\rho)-na-\sum_i h'_i(q_{j_i}-h'_i).
$$
Conditional on distinctness each position is still uniform, so $\mathbb E h'_i=H/b$ for (M). Averaging and charging zero on the other tuples proves
$$
                  d^n v\ge\gamma\min(B_*,N)\,v/\rho-\pi A_* .
$$
Consequently $v/\rho\le \pi A_*/(\gamma\min(B_*,N)-d^n\rho)$. For (A) use the more precise
$$
                  d^n v\ge\pi\min(B_*,Nv/\rho-na) .
$$
The first alternative is impossible since $v\le\rho$ and $d^n\rho<\pi B_*$. Hence $v/\rho\le na/(N-d^n\rho/\pi)$ in that case. Finally, minimality against $C$ gives $b^{-1}\sum_j\dim\mathcal D_j C\ge d(\rho-v)$, proving (M) and (A).

These tests use degree-$n$ polynomials in the original first marks; the product lower bound does not claim that whole rank-one column configurations are independent in the genuine contact quotient.

## 4. Two additional variants of (A)

**Ordered pivots.** For the unprojected test (A), one may replace $B_*$ by
$$
 B_{\rm ord}=\sum_{u=0}^{a-1}[z^u](1+z+\cdots+z^{q-1})^n .
$$
In the product on a fixed distinct tuple of columns, choose $q$ ordered forms in each $L_{j_i}$ in joint linear general position (every subset of at most $a$ is independent). This is possible for their independent generic parent planes: take independent general lists of forms first and complete the bases of the parent dimensions $q_{j_i}$. This is a dominant parametrization of the parent planes. In particular the assertion is simultaneous over all distinct tuples, with separate choices of bases permitted for the tests.

Number the forms in each list from zero. For every tuple $t=(t_1,\ldots,t_n)$ with $0\le t_i<q$ and $\sum_i t_i\le a-1$, take the product of the indicated forms. To test this product choose a vector annihilated by the $t_i$ earlier forms in each list, but not by any indicated form. This is possible by joint linear general position and avoidance of finitely many hyperplanes. The product for $t$ is nonzero there, while any tuple with even one smaller entry gives zero. Ordering by total index sum now gives a triangular evaluation matrix with nonzero diagonal, proving the stated dimension lower bound. The evaluation on the actual generic outside nonowners is then as in (8); these triangular test vectors are only a proof of polynomial independence.

**Long selections.** Instead of (3) of TORUS one may use OLD_CODE_GROWTH §1 at $H+\rho\le\lfloor b/2\rfloor$ and $r-H-\rho\ge\max(b,2\rho)$. Take one generic genuine contact direction with nonzero first velocity on each of $H+\rho$ labels. The argument there gives selected lift independence and full spark outside, so the same (1) of TORUS applies with $N=r-H-\rho$ and $P_*=(H+\rho)w$. All of (M), (A) and the ordered-pivot variant then hold with this outside count. One keeps fixed the selected indices on the relevant generic rank stratum. Their number need not be at most $a$.
