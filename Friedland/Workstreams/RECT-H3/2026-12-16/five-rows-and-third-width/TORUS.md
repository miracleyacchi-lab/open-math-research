# A moving-quotient growth bound for genuine outside relations

**M.** The first result is a necessary condition on genuine defects. Its lower bound is **uniform over the moving quotient** as well as the full-spark coefficient list. It keeps the ambient loss $H$ in the individual column dimensions, not as an additive $\rho H$ in the rank test. The numerical application is separate.

All references below are under Friedland/Workstreams/RECT-H3 at 460ee1606f18e241b197b20950df43c90e6314b1. For the actual-contact input use CONTACT_FLAG, EXACT_CONTACT_FLAG, the selected-plane argument in EFFECTIVE_FIRST_10000 §3 and the whole-plane first-axis theorem §1, and 2026-12-15/first-layer-half-square-and-cut-lattices/MOVING_RADIAL.md. The balanced-list normalization and the monomial method originate in OLD_CODE_GROWTH. Work over $\mathbb C$.

## 1. Exact incidence hypothesis

Let the $r$ generic pair factors be $x_i,y_i$ in dimensions $a,b$, with independent products $R_i=x_i\otimes y_i$. Write
$$
 V=(\mathbb C^a\otimes\mathbb C^b)/\langle R_i\rangle,\qquad E=\dim V,\qquad
 U_i=\operatorname{im}(x_i\otimes\mathbb C^b\longrightarrow V).
$$
For a specified outside set $I$ of $N$ labels, assume that at generic marks there are an arbitrary $H$-plane $S\subset V$ and a full-spark list $\alpha_i\in\mathbb C^\rho$ on $I$ such that
$$
        \dim\sum_{i\in I}\alpha_i\otimes\overline U_i\le P_*,
 \qquad \overline U_i=(U_i+S)/S\subset V/S.                     \tag{1}
$$
Here full spark means every $\rho$ labels are independent. Neither $S$ nor the coefficients have to be independent of the marks or of each other.

Write $q=\lfloor E/b\rfloor\ge1$. For any integer $n\ge1$ and real $d>0$ satisfying
$$
     N\ge2\rho,\qquad d^n\rho<N,\qquad
                 d^n\rho\le\binom{q+n-1}{n},
$$
we prove the necessary condition
$$
 \boxed{\quad d\rho\left[b-\frac Hq-\frac{ab}{N}
                 -\frac{ab+(q+1)H}{N-d^n\rho}\right]\le P_*.\quad} \tag{2}
$$

### 1.1. Why this is a genuine necessary test

In strict long H3 take $L=a+b-2,\ r=R,\ E=ab-r,\ D=c-L>0$. For a generic defect use $S=\sum_i J_i,\ H=\dim S,\ m=\dim J_i>0,\ Z=S^\perp,\ Z_i=Z\cap K_i$, where $T_i$ is the projected pair tangent and $K_i=T_i^\perp$. Write $w=\dim Z-\dim Z_i$; thus $\dim(S\cap T_i)=L-w=m+j$ with $j\ge0$. At either support, (1) holds with
$$
 I=\{\text{all but the first }a\text{ labels}\},\quad N=r-a,\quad
 P_*=(H+\rho)w
$$
whenever
$$
 H+\rho\le a(m+j),\qquad \lceil(H+\rho)/a\rceil\le b-a .
                                                               \tag{3}
$$
We recall the proof to specify exactly which quotient is tested. Select $H+\rho$ directions evenly on the first $a$ labels from the genuine spaces $S\cap T_i$. Their tangent lifts are independent modulo the selected radials by the cited selected-plane argument. Indeed, modulo its own second mark, the projection of the chosen subspace at any one label has dimension at most $b-a$. The other selected second marks are independent modulo it: all other marks span modulo it and have equal generic ranks on subsets of a given size by permutation symmetry, first making just that label's auxiliary selection. These finitely many opens remain simultaneous on adjoining the remaining general subspaces. In a relation, projecting modulo all selected second marks and using independence of the selected first marks first forces each total projective second velocity to vanish. Independence of the selected second marks then does the same for the first velocities.

Retain a basis of the directions' image in $V$, of size $h\le H$, and $\rho$ extra directions. Write their scalar relations as
$$
       \sum_l A_{le}X_l=\sum_i C_{ie}R_i\quad(1\le e\le\rho).
$$
Here $X_l$ is a kept lift at label $i(l)$. On outside labels $\alpha_i=(C_{ie})_e$ have rank $\rho$ by independence modulo the selected radials. They are full spark by permutation symmetry on the outside labels of this irreducible constant-rank construction: the same retained subset works on a dense open, and the ranks tested are independent of the chosen scalar-relation basis.

For $F:\mathbb C^\rho\to Z$ impose $F((A_{le})_e)\in Z_{i(l)}$, at cost at most $(h+\rho)w$. Applying MOVING_RADIAL to the resulting tensor identity yields $F(\alpha_i)\in Z_i$ for all $i\in I$. In particular every such $F$ annihilates the left side of (1) in the pairing with $\operatorname{Hom}(\mathbb C^\rho,Z)$. This proves (1) with the asserted bound; no step lifts this rank estimate to $V$ by spending an extra $\rho H$.

## 2. Simultaneous degeneration, including the unknown plane

Distribute the $r$ second marks among coordinate columns with balanced owner counts, choosing generic first marks. There are $a-q_j$ owners of column $j$, where $q_j\in\{q,q+1\}$ and $\sum_j q_j=E$. The products remain independent and $V=\bigoplus_j V_j$, each $V_j$ the first space modulo that column's owner marks. Here $U_i$ is a direct sum of lines, one per column not owned by $i$.

Approach this prescribed configuration by points satisfying (1). This is justified by density of the constructible generic incidence image and independence of the limiting radials. The quotient bundle is trivializable on a nonzero radial minor chart containing the limit. For every approaching point put the outside coefficient list in radial isotropic position: individual nonzero rescalings and a common invertible transformation give unit rows satisfying
$$
           \sum_{i\in I}\alpha_i\alpha_i^*=(N/\rho)I_\rho .
$$
Indeed minimize $\log\det\sum_i e^{t_i}\alpha_i\alpha_i^*$ on $\sum_i t_i=0$ using the original list. Cauchy–Binet and full spark give coercivity, since the largest $\rho$-subset sum is positive on the unit sphere in this hyperplane. At a minimum the leverage scores are equal; multiply the rescaled vectors by the inverse square root of their frame operator and renormalize. This preserves (1). Pass to a subsequential limit of the unit vectors and of the $H$-planes in their compact Grassmannian. The limiting vectors still satisfy the displayed identity, so every subset of $M$ labels spans dimension at least $\rho M/N$ by taking traces. Full spark at the limit is not asserted.

The upper bound (1) persists, since it is a closed minor condition on the images of the explicit generators modulo the moving plane. Equivalently add $\mathbb C^\rho\otimes S$ to the unprojected sum and test rank at most $P_*+\rho H$; the subtracted dimension $\rho H$ stays constant. Now act on $V$ by scalar weights on each $V_j$, all distinct integral powers of one parameter. Every $U_i$ is invariant, so acting on $S$ alone still preserves (1). Taking the Grassmannian limit as the parameter tends to zero gives a torus-fixed $S=\bigoplus S_j$, $S_j\subset V_j$, $\sum h_j=H$ where $h_j=\dim S_j$. Indeed the limit is fixed by every nonzero value of the one-parameter group and hence splits by its distinct weights. This is a second limit with the coefficient vectors fixed. It is only the necessary incidence (1) that survives these limits; no contact-space genericity or differential motion is assumed there.

## 3. Uniform polynomial evaluation and a penalized growth test

Fix a column and put $h=h_j,\ p=q_j-h$. If $p=0$ take its lower bound zero. For $p>0$, delete all outside owners and those additional outside labels whose projections in $V_j/S_j$ vanish. At most $a-q_j+h\le a$ labels have been deleted: modulo the owner first vectors, the remaining first marks are generic and in linear general position. In particular the row code of the surviving $\alpha_i$ (row space of the matrix with columns $\alpha_i$) has dimension at least $\rho(1-a/N)$ by isotropy. Denote this complex linear code by $C\subset\mathbb C^{I_j}$, where $I_j\subset I$ is the set of surviving labels. Explicitly its words are $(\ell(\alpha_i))_{i\in I_j}$ with $\ell\in(\mathbb C^\rho)^*$. Support is the set of coordinates with nonzero entry. There is **no** minimum-support assumption after taking limits; the identity in §2 implies only the dimension-dependent trace bound used below.

For every subset of the surviving labels of size $s$ the rank of the degree-$n$ homogeneous evaluations at the projected first marks is at least
$$
                 \min\left(\binom{p+n-1}{n},\ s-hp\right).     \tag{4}
$$
This holds **simultaneously for every choice** of the $h$-plane. Indeed condition first on the owner marks. For any fixed plane and any evaluation rank $v<\binom{p+n-1}{n}$, choose $v$ of the evaluations forming a basis. Each other mark must lie in the inverse image of a proper linear section of the Veronese image, costing at least one dimension separately: the projected Veronese spans its whole ambient space. The $h$-plane costs $hp$ dimensions. Thus $s-v\le hp$ at generic marks. There are only finitely many index subsets, dimensions, basis choices and columns. The required open is chosen at the prescribed first marks before taking any limit. This is why dependence of the limiting plane on all marks is harmless.

Normalize surviving projected points to an affine chart, by choosing a linear coordinate nonzero on all of them. Rescaling individual projected vectors does not alter the ranks. Let $\mathcal T$ be the span of the diagonal matrices of the $p$ coordinates including the identity. The column contribution in (1) is exactly $\dim\mathcal T C$. Write
$$ d_j=d(1-h/q)_+ . $$
For $d_j>0$ we have $d_j^n\rho\le\binom{p+n-1}{n}$, by comparing the $n$ factors in the binomial coefficients and using $p\ge q-h$.

Choose a subspace $W\subset C$, allowing zero, minimizing
$$                       \dim\mathcal T W-d_j\dim W . $$
For every $W'\subset W$ this gives
$$
 \dim\mathcal T W-\dim\mathcal T W'\le d_j(\dim W-\dim W').
$$
Consequently $\dim\mathcal T^n W\le d_j^n\dim W$. To check the iteration, add diagonal monomials $A$ one by one to a list spanning a monomial space $\mathcal D$. For the previous span $\mathcal D_0$ put $W'=\{w\in W:Aw\in\mathcal D_0 W\}$. The increment in $\dim\mathcal D W$ is $\dim W-\dim W'$, while the increment in $\dim\mathcal T\mathcal D W$ is at most $\dim\mathcal T W-\dim\mathcal T W'$ by commutativity. Sum over the list and use successively the spaces of monomials through each degree.

A general vector of $W$ has support at least $N\dim W/\rho-a$ on the surviving coordinates. Indeed lift $W$ linearly into the original row code of dimension $\rho$; the labels identically zero on this lift have their coefficient vectors in a subspace of dimension $\rho-\dim W$, so the trace estimate applies before the deletions. By (4),
$$
 d_j^n\dim W\ \ge\ \dim\mathcal T^n W
  \ \ge\ \min\left\{\binom{p+n-1}{n},\
                       N\dim W/\rho-a-hp\right\}.
$$
When $\dim W=\rho$ and the binomial equals $d_j^n\rho$ the first alternative could tie. To avoid any tie first use a strictly smaller $d$ in the argument and pass to the limit at the end. Thus
$$
      \dim W\le \frac{\rho(a+hp)}{N-d^n\rho},\qquad
      \dim\mathcal T C\ge d_j(\dim C-\dim W)
$$
by minimality against $C$. In particular the column contribution is at least
$$
        d\rho\left[1-h/q-a/N-\frac{a+(q+1)h}{N-d^n\rho}\right] .
$$
This is automatic if $d_j=0$. The contributions add directly across columns by the splitting in §2, proving (2).
