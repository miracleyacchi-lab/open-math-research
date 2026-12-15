# Two projected incidences for higher Gale ranks

Work at the generic projective kernel-bundle point as in the rank-three proof. Let $T$ be the associated nonzero trilinear annihilator of all marked tangent spaces. Take its actual support dimensions $v,p$ in the second and third factors. In this order $p$ is precisely the generic Gale span rank. Write
$$
 T(x,y,z)=(My)^t A(x)(Nz)
$$
where $M:\mathbb C^b\to\mathbb C^v,\ N:\mathbb C^c\to\mathbb C^p$ are surjective, $A(x)$ is a linear $v\times p$ matrix, and its common left and right kernels are zero. Set $\eta_i=My_i,\ \zeta_i=Nz_i,\ A_i=A(x_i)$. They satisfy
$$
 A_i\zeta_i=A_i^t\eta_i=0,\qquad \eta_i^t A(x)\zeta_i=0\quad(\text{all }x).
$$
Since $r>c\ge b\ge a$ and the original marked triples are generic, $\eta_i,\zeta_i$ each span their full respective spaces; by symmetry they are nonzero and full spark. The global argument uses permutation symmetry of the irreducible projective bundle only for these generic points, not for arbitrary systems of special triples.

Let
$$
 W_i=\mathrm{im}A_i,\quad R_i=A(\mathbb C^a)\zeta_i,\quad Q_i=W_i+R_i,\qquad
 t=\dim W_i,\ k=\dim R_i,\ w=\dim Q_i.
$$
Here $k$ is the marked matrix rank from the original incidence, and $1\le t\le\min(v-1,p-1)$. Symmetry makes all these numbers independent of the label. Define $d$ as the rank of the linear map
$$
 x\longmapsto\big[A(x):\ker A_i\to\mathbb C^v/W_i\big].
$$
Evaluating the displayed map on $\zeta_i$ gives $d\ge w-t$.

## Necessary projected-incidence inequality

For any $0\le d_0\le d$,
$$
 (t+d_0)r\ \le\ \min(vb,pc)+a t(v+p-t)-v^2-p^2+a d_0. \tag{P}
$$
To prove it, retain only $M$ and forget $N$, projecting onto the data $(x_i,y_i)_i$. First choose all of $x_1,\ldots,x_a$ freely as a basis. Then the $a$ matrices $A_i$ at those points determine $A$ and cost at most $a t(v+p-t)$ parameters. For each remaining $x_i$ the rank-$t$ condition has differential rank $d$ at that point: normalize $A_i$ to the identity block and use the Schur-complement equations in the complementary block. Thus each such point costs at least $d_0$ in codimension after $A$ is fixed, even if the rank locus has other strata. The choice of $M$ adds $vb$, and each $A_i^tMy_i=0$ costs $t$ conditions on the independent $y_i$. The action of $\mathrm{GL}_v\times\mathrm{GL}_p$ by changes of core coordinates is free on these retained parameters: $M$ surjective fixes the first change, and zero common right kernel fixes the second. Its orbits are contained in the fibers over the data, so subtract $v^2+p^2$. This proves the inequality with $vb$; forgetting $M$ instead gives $pc$ by the transpose argument. When forgetting a projection impose only the retained necessary rank and kernel conditions, not any new constraints on the omitted labels.

## A uniform graph bound

Trivially $v\le at$ and $v\le pk$ from the first $a$ independent $x_i$ and first $p$ independent $\zeta_i$. For every pair $i\ne j$ consider
$$
 H_{ij}=\langle A_i\zeta_j,A_j\zeta_i\rangle\subset Q_i\cap Q_j .
$$
By permutation symmetry both vectors are nonzero and their span has common dimension $e=1$ or $2$. The sum of all $H_{ij}$ over $j\ne i$ equals $Q_i$. If $e=1$ then $W_i=R_i$, so $w=k=t$. At a fixed vertex the span of any $s$ incident edges has the same dimension by symmetry. That dimension increases by at least one on incrementing $s$ until it equals $w$: otherwise all other edges are already in the current span. Adding $Q_1,\ldots,Q_a$ in order yields
$$
 v\ \le\ aw-\sum_{j=2}^a \min(w,j+e-2).\tag{G}
$$
Indeed their sum contains all $W_j$ for a basis of the first factor and hence is the full second support.

Suppose $d=0,\ t=k=a-1,\ p-t\ge2$. Then (G) with $e=2$ still holds even if the directed edge pairs themselves are proportional. In this case $Q_i=W_i=R_i$ and $A(x)\ker A_i\subseteq W_i$ for every $x$. If $\dim(W_i\cap W_j)=1$ for any pair then this holds for every pair. Fix $i$. For each $z\in\ker A_i$ the map $F_z:x\mapsto A(x)z$ kills $x_i$ and sends every $x_j$, $j\ne i$, to the line spanned by $A_j\zeta_i$ (zero allowed). Since $F_{\zeta_i}$ has rank $a-1$, it identifies the quotient by $\mathbb Cx_i$ with $W_i$. On this quotient the induced endomorphism sends $a$ points in linear general position to their respective lines. It is scalar: use a basis and one extra vector with no zero coordinates. Thus every $F_z$ is a scalar multiple of $F_{\zeta_i}$, impossible since $z\mapsto F_z$ is injective and $p-t\ge2$. Consequently all intersections have dimension at least two. Apply the same growth argument to the spaces $W_i\cap W_j$ instead of $H_{ij}$, since they too span $W_i$.


These bounds concern any p; this packet does not claim they contradict every p≥6.
