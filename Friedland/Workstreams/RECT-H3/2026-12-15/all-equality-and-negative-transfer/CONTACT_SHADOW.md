# Local contact shadow, not assuming a bounded-rank plane

In the notation of [the common-contact proof](../uniform-high-rank-contact/PROOF.md), let $m=L-w-j$, $\lambda=\operatorname{rk}(D_i|_{\ker H_{F_i}})$,
$\rho=p+2k+\lambda-2w-j\ge1$. Let $n=ab-p$ if $p<c$, and $n=r$ if $p=c$. Define $g_\rho(n)$ as the least upper shadow size of $n$ monomials in $\rho$ variables of one sufficiently large degree, multiplying by all variables. Equivalently, when $\rho\ge2$, take the first $n$ lex monomials of the least degree $D$ such that $\binom{\rho+D-1}D\ge n$, and take the size of their shadow; set $g_1(n)=n$ as the constant-ratio convention. By [Mermin–Peeva, Hilbert functions and lex ideals, Theorem 2.18(1)](https://pi.math.cornell.edu/~mermin/papers/Hilbert_functions_and_lex_ideals.pdf#page=8) the lex segment minimizes this size, and in every larger degree that segment differs only by a common power of the first variable. In particular
$$
 g_\rho(n)\ge \frac{\rho+D}{D+1}n\qquad(\rho\ge2).
$$
Indeed each degree-$D$ exponent $\alpha$ sends weight $\alpha_i+1$ to its successor in direction $i$, sending total $D+\rho$ with each successor receiving at most $D+1$.

For every generic defect, **including noncontained $P$**, the following test holds:
$$
 \boxed{\quad \nu+r(2w+j)+g_\rho(n)\le p(ab-p+c).\quad}
$$

## Upper bound

The smooth incidence bundle uses projective pair labels on affine charts and affine third vectors, so has dimension $r(L+c)+\nu$. At a general point the projection to $T$ is constant rank and its tangent kernel has dimension $r(m+c-w)$, by the equations for $\dot T=0$ above. Thus its image dimension is $\nu+r(2w+j)$. Project further to $P=\operatorname{im}T$. A fiber has dimension at most $cp$ since $T:C\to P$. It follows that the closure of the image in the Grassmannian has dimension at least $\nu+r(2w+j)-cp$. At a general point this image closure is smooth and the projection onto it is submersive. This uses only the constant rank theorem on the maximal-rank locus of the algebraic maps in characteristic zero.

Fix such a $T$ and take small open neighborhoods of the labelled configuration in the smooth fixed-$T$ fiber. Let $M\subset P\otimes P^\perp_{\rm amb}$ be the span of all tensors $G\otimes R$, $G=Tz$, $R=x\otimes y$, from any one label on those neighborhoods; here $P^\perp_{\rm amb}\subset A\otimes B$ is before quotienting by the marked radials. For every such point the full tangent space of the same Grassmannian image at $P$ annihilates $G\otimes R$. Indeed lift any tangent direction to the incidence at this point and differentiate $(Tz)(R)=0$. Pair and third-vector derivatives vanish by singularity. Thus
$$
 \dim M\le p(ab-p+c)-\nu-r(2w+j).
$$

## Lower bound

The span of all the $R$ here has dimension at least $n$. It contains the $r$ original independent radials. Its quotient by their span contains the derivatives of the pair maps in every $J_i$ direction, since these are fixed-$T$ tangent directions. For $p<c$ these $J_i$ span $(W/P)^*$ by the contact lift, giving the full ambient annihilator of dimension $ab-p$.

Process labels successively. Modulo the span of earlier radial vectors, the radial map of this label has some span dimension $n_i$. Projecting $M$ by the same quotient in the second tensor factor kills all preceding tensor spaces, so their successive dimension gains are at least the dimensions of the spans of these projected tensor maps. At this label the differential rank of the projective map $[G]$ is at least $\rho-1$ by the fixed-$T$ calculation. Normalize one nonvanishing coordinate of $G$ to one and take $\rho-1$ independent affine coordinate ratios, centered at their values, as part of an analytic coordinate chart. The coordinate germ space of the projected radial map has dimension $n_i$ (take small connected neighborhoods). The tensor coordinates therefore contain those $n_i$ independent germs and all their products by each of the chosen $\rho-1$ coordinates. Normalizing $G$ only multiplies the entire tensor map by a nonvanishing scalar, so leaves its linear span unchanged.

Use any graded monomial order on local power series, taking the **first** monomial. By elimination choose a basis with distinct first monomials. Products as above have first monomials obtained by leaving each unchanged or multiplying by a chosen coordinate; distinct first monomials guarantee independent germs. Group monomials by label and by exponents of the unused local variables. For $\rho\ge2$ translate the resulting finite sets of exponents in $\mathbb N^{\rho-1}$ far enough along the first axis to keep all groups and their one-step shadows disjoint. There are at least $n$ exponents in total. Retain $n$ and homogenize them to one large degree using an extra variable. Keeping an exponent unchanged corresponds exactly to multiplying by the homogenizing variable; hence the sum of dimension gains is at least $g_\rho(n)$. For $\rho=1$ retaining the original germs already gives $n$. Combining the two bounds proves the test.
