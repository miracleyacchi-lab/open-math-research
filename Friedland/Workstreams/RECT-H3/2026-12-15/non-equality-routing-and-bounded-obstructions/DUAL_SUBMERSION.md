# A dual Gale rank test from a submersive auxiliary sum

Work at the general point of the simultaneous Gale kernel bundles. Put $N=ab$, $L=a+b-2$, $E=N-r$. Write $R_i=x_i\otimes y_i$, $W^*=(A\otimes B)/\langle R_i\rangle$, and identify the projective pair tangent space at $R_i$ with its image $K_i^\perp\subset W^*$, of dimension $L$. Let $\beta_i\in K_i^\perp$ be the nonzero Gale left labels spanning $Q$ of dimension $q$. All statements are generic; the choices of these lines and of the labels are equivariant under label permutations, on an irreducible parameter family, as in HIGHER_RANK.md.

**Theorem.** For any integer $q<t<a$ put $e=t-q$, $R=r-t$. Suppose $R\ge e$ and
$$
 2R(R-e+1)\ \ge\ e(a+b)(N+R). \tag{1}
$$
Then
$$
 \boxed{\quad t(L-1)\ \ge\ (t-q)(E-q).\quad} \tag{2}
$$
The hypothesis can be weakened to
$$
 2K(R-e+1)>eN+(e-1)R,\qquad
 K=\min\{k:1\le k\le a,\ k(a+b-k)>R\}. \tag{3}
$$
Indeed $K>R/(a+b)$ makes (1) sufficient. The same proof applies if the $\beta_i$ are any generically defined, permutation-symmetric family of nonzero tangent lines, not necessarily Gale left labels. One may use an irreducible incidence family dominating the generic configurations for this purpose.

## The auxiliary submersion

Take $R$ generic old pair labels $R_j$ and arbitrary nonzero vectors $u_j\in\mathbb C^e$ such that every $e$ of them are independent. Under (3), the map
$$
 ((x_j,y_j,u_j))_j\longmapsto \sum_j u_j\otimes R_j
$$
has surjective differential at every such tuple. Use projective pair charts and affine $u_j$; the chart scalings are absorbed by $u_j$.

First every nonzero bilinear form vanishing at the $R$ generic pairs has rank at least $K$. Indeed the projective rank-$k$ locus has dimension $k(a+b-k)-1$, and for a fixed nonzero form each independent pair on its zero set costs one dimension. The projective rank dimension follows by a full-rank factorization modulo change of basis. Now a nonzero annihilator of this differential would be a linear map $F:\mathbb C^e\to(A\otimes B)^*$ such that every value vanishes on all $R$ pairs (vary $u_j$), and $F(u_j)$ is separately singular at pair $j$ (vary that pair and use radial vanishing). At most $e-1$ of the $u_j$ belong to $\ker F$ by full spark. For fixed $F$ and projective classes $[u_j]$ the other pairs must each be in a product of projective kernels of codimension at least $2K$, or the conditions are impossible. Allowing $eN-1$ parameters for projective $F$ and $(e-1)R$ for these classes, and dropping all further constraints, gives a dimension strictly smaller than $RL$ under (3). This uniform incidence count discards no possible dependence of the $u_j$ on the original pairs. The conclusion is for all full-spark choices over a generic old configuration.

## Selected tangent directions and full spark of the old coefficients

Select the first $t$ labels. Lift the lines of their $\beta_i$ to nonzero projective tangent directions, then to tangent representatives
$$
 X_i=\dot x_i\otimes y_i+x_i\otimes\dot y_i
$$
using arbitrary local charts. At a generic point the $X_i$ are linearly independent modulo the span of the selected $R_i$. Here is why. If $\dot x_i$ is nonzero modulo $x_i$, then it is outside the span of the first factors of **every** $t$-set containing $i$. Otherwise generic label symmetry fixing $i$ makes it lie in every such span; taking subsets of a basis of $a$ labels containing $i$ gives intersection $\mathbb C x_i$ since $t<a$. The same holds on the second side. At least one of the two projective velocities is nonzero. Project a putative relation modulo the selected first factors. Independence of the selected $y_i$ forces every coefficient with a nonzero first velocity to vanish. Transpose for the other coefficients. All these tests are invariant under radial changes of lift.

The $t$ images in $W^*$ have rank $q$ by label symmetry (some $q$ are independent since the full list spans). Their relations form an $e$-plane $H\subset\mathbb C^t$. Choose its row basis in a Grassmann chart, giving entries $H_{\alpha i}$. There are uniquely determined coefficients $u_j\in\mathbb C^e$ such that
$$
 \sum_{i=1}^t H_{\alpha i}X_i
   =\sum_{j=1}^r (u_j)_\alpha R_j\qquad (1\le\alpha\le e),
$$
by independence of the full radial list. On the $R$ old labels $j>t$ this coefficient matrix has row rank $e$, by the independence modulo selected radials just proved. Some $e$ old columns are therefore independent, and every choice is so by permutation symmetry of the old labels fixing all selected labels on the generic irreducible incidence family. This statement is unchanged by row basis, radial lifts, normalization of the tangent lines, and rescaling individual old pair representatives.

## Dimension count

Use as independent incidence parameters the $r$ projective pairs, the $t$ projective tangent directions (each of dimension $L-1$, choosing representative in a chart), $H$ in a Grassmann chart of dimension $eq$, and all $r$ affine coefficient vectors. Impose the $eN$ scalar equations displayed above. Their differential is surjective at the generic witness by varying only old pairs and their coefficient vectors, as proved in the auxiliary submersion; the selected representatives and $H$ are kept fixed. Thus the local dimension of this incidence equals
$$
 rL+t(L-1)+eq+er-eN .
$$
It must be at least $rL$ since the witness family dominates the pair configurations. This proves (2). No additional global scalar subtraction is made: each selected tangent direction has already been projectivized.


## A uniform lower bound when \(E\ge2L\)

If \(a\ge28\), then any generic left obstruction has
\[
                  q\ge \left\lceil\frac{\lfloor a/14\rfloor}{3}\right\rceil .
\]
This is not a lower bound on the defect dimension: it is a lower bound on the span of the labelled components of one general left relation. In particular it also gives \(p\le E-\lceil\lfloor a/14\rfloor/3\rceil\) by Gale orthogonality.

Take \(t=\lfloor a/14\rfloor\) and assume \(q<t/3\), so \(e=t-q>2t/3\). Put \(R_0=ab/3-t\le R\), since \(r\ge ab/3\), and write \(N=ab\). The function \(2R(R-e+1)/(N+R)\) increases for \(R\ge e\). At \(R_0\) both \(R_0\) and \(R_0-e+1\) are at least \(13N/40\): indeed \(2t/N\le1/(7b)\le1/196\). Also \(N+R_0\le 4N/3\). Hence the ratio is at least \((3/2)(13/40)^2N>N/7\ge e(a+b)\), verifying (1). But \(E-q\ge2L-t/3>3L/2\), so \((t-q)(E-q)>tL\) contradicts (2).
