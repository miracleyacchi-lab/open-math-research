# No common tangent direction in the radial quotient when $r>5L+11$

Write $N=ab$, $L=a+b-2$, $E=N-r$, and $d=E-L$. Consider $r$ generic labelled pairs in dimensions $4\le a\le b$, with $d\ge1$. Put $R_i=x_i\otimes y_i$, $W^*=(A\otimes B)/\langle R_i\rangle$. Write $T_i=x_i\otimes B+A\otimes y_i$ for the actual affine pair tangent and $K_i\subset W$ for its annihilator. The projected tangent is $K_i^\perp\subset W^*$ of dimension $L$: modulo $T_i$ the $r-1$ other labels project to independent generic rank-one points in $(a-1)\times(b-1)$. In particular $\dim K_i=d$.

**Theorem.** If $r>5L+11$ then $\bigcap_i K_i^\perp=0$. There is no bound on the Gale rank in this theorem. In particular it applies to the common line produced by vertical and dual feedback, eliminating the need to handle the last two positive values of $d$ separately.

## From a common direction to scalar pencils

Suppose otherwise and take a generic nonzero vector in the common intersection, working on the irreducible vector bundle over the open of constant intersection dimension. Its ambient representatives $v\in A\otimes B$ also form an irreducible family. Work with affine nonzero label vectors. For each $i$ take $X_i\in T_i$ representing that class. Write
$$
 X_i=v+\sum_j a_{ij} R_j .
$$
Only the diagonal coefficient depends on the choice of $X_i$ since $T_i$ meets the radial span in $\mathbb C R_i$. For each fixed $j$, the off-diagonal $a_{ij}$ are pairwise distinct. Otherwise the permutation symmetry of the generic bundle gives a single off-diagonal value in each column. Adding these multiples of the radials to $v$ then gives a representative simultaneously in all $T_i$, impossible: three generic affine tangents already have zero intersection by choosing the first three vectors on each side as coordinate vectors. Similarly the $K_i$ are pairwise distinct; otherwise all would be equal, whereas $\bigcap_i K_i=0$ since the first factors span and $d>0$.

Use local analytic sections through this generic point as the pairs vary; the lifts $X_i$ can be made analytic by linear elimination. Put $U_j=(A/\mathbb Cx_j)\oplus(B/\mathbb Cy_j)$ and $\pi_j:W\to U_j^*$, $G\mapsto G(dR_j(\cdot))$, a surjection with kernel $K_j$. Define $A_j:W\to U_j^*$ by $A_j(G)=-G(\partial_j v)$ using a chosen affine chart of velocities. For $i\ne j$, varying just pair $j$ keeps $T_i$ fixed, so evaluating the differentiated equation on $G\in K_i$ gives
$$
 A_j|_{K_i}=a_{ij}\pi_j|_{K_i}.
$$
All derivatives here evaluate the original form $G$ on ambient tangent vectors; $G$ is not differentiated.

## A common rational parameter

Fix a pivot label $\ell$. The pencil $A_\ell-u\pi_\ell$ has rank $L$ except possibly at the zeros of one fixed maximal minor with leading coefficient nonzero, at most $L$ exceptional finite parameters. Its generic kernels give a rational map to the Grassmannian of $d$-planes in $W$, denoted $K(u)$. This extends over the projective line by cancelling common zeros in homogeneous Plücker coordinates. It satisfies the pencil equation everywhere and $K(\infty)=K_\ell$ since $\pi_\ell$ is onto. For all nonpivot labels except at most $L$ bad ones,
$$
 \lambda_i=a_{i\ell},\qquad K(\lambda_i)=K_i .
$$
The $\lambda_i$ are distinct. Call these nonpivot labels good.

Fix any good $j$. On the generic kernel $A_j$ and $\pi_j$ are proportional as linear maps:
$$
 A_j|_{K(u)}=g_j(u)\pi_j|_{K(u)}
$$
with a rational scalar. Indeed, a kernel basis after clearing the chosen pivot determinant has entries of degree at most $L$, by Cramer's rule. Flatten the two restricted maps into vectors. Their two-by-two minors of degree at most $2L$ vanish at all good $\lambda_i$ with $i\ne j$, more than $2L$ points. The second vector is not identically zero by distinctness of the $K_i$.

A pole requires $\pi_j|_{K(u)}=0$ in a local regular frame, hence $K(u)=K_j$. This is impossible at infinity, and at a finite parameter it forces $u=\lambda_j$ by comparing the two pencil equations on $K_j\not\subset K_\ell$. The pole is at most simple: extend $G\in K_j\setminus K_\ell$ as a local analytic section $G(u)\in K(u)$ near $\lambda_j$. Then
$$
 (A_\ell-\lambda_j\pi_\ell)G'(\lambda_j)=\pi_\ell G\ne0 ,
$$
so $G'(\lambda_j)\notin K_j$ and $\pi_jG(u)$ vanishes to exactly first order. Since the scalar takes distinct off-diagonal values it is nonconstant. Thus
$$
 g_j(u)=\alpha_j+\frac{\beta_j}{u-\lambda_j},\qquad
 \alpha_j=a_{\ell j},\quad\beta_j\ne0 .
$$

## Three selected differences and a conic

Choose three good labels $i=1,2,3$ after relabelling. For every other good label $j$, the coefficient vector in the three equations $X_i-X_\ell=\sum_j (a_{ij}-a_{\ell j})R_j$ is
$$
 u_j=\beta_j\big((\lambda_i-\lambda_j)^{-1}\big)_{i=1}^3 .
$$
Projectively these are distinct points on a smooth conic: after multiplication by the common denominator the three quadratics are independent by evaluation at the three $\lambda_i$. There are $M\ge r-4-L>3(a+b)+a$ such old good labels.

For **any** distinct conic parameters as above on these generic old labels, the map $\sum_j u_j\otimes R_j$ has surjective differential varying the affine old pairs alone. In fact the statement holds for any projective image of the standard conic since an ambient invertible basis change preserves surjectivity. A nonzero annihilator would give a matrix polynomial $F(t)=F_0+tF_1+t^2F_2$, homogeneous in projective parameters, of general rank $k\ge1$ such that at each old label $F(t_j)$ separately kills both factors. The polynomials of general rank $k$ cost at most $3k(a+b-k)$ parameters by evaluation at three fixed distinct points whose ranks are at most $k$. A nonidentically zero $k$-minor has at most $2k$ roots. Allowing all $M$ projective parameters, the remaining pairs cost at least $2k(M-2k)$ conditions. This exceeds $3k(a+b-k)+M$ since $(2k-1)M>3k(a+b)+k^2$. Thus no such polynomial exists over generic old labels. Finitely many choices of the old index set cause no issue.

Finally count the three ambient difference equations, with the $r$ affine pairs, four arbitrary affine tangent vectors $X_i,X_\ell$ costing $4(L+1)$, three selected scalar parameters $\lambda_i$, two free scalars for each old good label, and three arbitrary coefficients at every remaining label, at most $4+L$ such labels. The extra parameters number at most $2r+5L+11<3N$. Yet the $3N$ equations have surjective differential by varying the old good pairs alone, holding coefficients and selected data fixed. Their local incidence dimension is strictly less than the dimension of the pair configurations. This contradicts dominance and proves the theorem.
