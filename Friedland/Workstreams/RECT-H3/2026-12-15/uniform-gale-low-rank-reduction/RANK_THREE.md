# No rank-three generic Gale obstruction in any strict RECT-H3 format

This is a necessary condition on a hypothetical generic defect, not an unconditional proof of H3. Work over the complex numbers. Write $S=a+b$, $L=S-2$, $r=\lceil abc/(L+c)\rceil$, $h=r-c$, with $4\le a\le b<c<(a-1)(b-1)$. In particular $h>0$.

Let $x_i\in\mathbb C^a,y_i\in\mathbb C^b$ and $\Gamma\in\mathbb C^{h\times r}$ be jointly generic. A Gale relation is an array of $a\times b$ matrices $F_i$ satisfying
$$
  \Gamma(F_i)_i=0,\qquad x_i^tF_i=0,\quad F_i y_i=0,\quad x_j^tF_i y_j=0\quad (i,j=1,\ldots,r).
$$
Suppose the generic kernel is nonzero. Choose a generic point of its projectivization over the open parameter set where the linear system has maximal rank. This is an irreducible projective bundle (and the open can be taken permutation invariant). Permutations therefore imply that all $F_i$ have a common matrix rank $k>0$, and that every three of them are independent if $P=\langle F_i\rangle$ has dimension three. We exclude this dimension. We do not assert exclusion for arbitrary special relations in the kernel.

## Uniform estimates

First,
$$
 2r\ge 3S+c-14,\qquad r\ge8.
$$
Indeed $f(c)=2abc/(L+c)-c$ is concave on $[b+1,ab-S]$. At the left endpoint $f>3S-15$, since
$$
  2ab(b+1)-(3a+4b-14)(a+2b-1)
 =2(a-4)b(b-4)-3a^2+17a-14
 \ge6+(a-4)(a-5)(2a-1)>0 .
$$
At the right endpoint $f=c+4c/(ab-2)>ab-S+2\ge3S-14$ by $(a-4)(b-4)\ge0$. Round to an integer. We also have $r\ge S-2$.

The marked pair forces $1\le k\le a-1$. For fixed $x_1,y_1$, rank-$k$ forms singular there are rank-$k$ matrices on an $(a-1)\times(b-1)$ block, of projective dimension $k(L-k)-1$. Each of the other $r-1$ independent pairs must solve a nonzero scalar bilinear equation. The incidence dimension over generic such pairs therefore requires $k(L-k)\ge r$. In particular $k\ge2$.

Write $m=k(S-k)$ for the affine dimension of the rank-$k$ locus. If $\dim P=3$, choose $F_1,F_2,F_3$ as the actual labelled basis, costing at most $3m$ parameters, and $3(r-3)$ coefficients of the remaining matrices. Subtract one for common projectivization. Given this array, the Gale equations cost $3h$ parameters of $\Gamma$, and the pair conditions cost at least $2kr$ parameters of the $r$ independent pairs, since the $i$th pair lies in $\ker F_i^t\times\ker F_i$. The relative dimension over the parameter space is thus at most $v(k)-1$, where
$$
 v(k)=3[k(S-k)+c-3]-2rk .
$$
Any saving of at least $v(k)$ precludes dominance. For $k\ge3$, $v(k)\le v(3)\le6$, since $v(k)-v(3)=(k-3)[3(S-k-3)-2r]\le0$.

## A minor does not vanish identically on P

If some $(k+1)$-minor is nonzero on $P$, each of the remaining $r-3$ coefficient vectors satisfies a nonzero polynomial, saving $r-3$. There are only finitely many choices of minor.

If the restriction of $P$ to $\ker F_i^t\times\ker F_i$ is nonzero at one label, it is nonzero at every label of the generic projective bundle point by permutation symmetry. In this case the common scalar evaluations cost at least one more condition per pair, saving $r$ independently of the coefficient count. Otherwise the vanishing restriction at label one saves at least two parameters: $F_2,F_3$ each satisfy at least one fixed nonzero linear equation given $F_1$, and the rank-$k$ locus is irreducible and spans the matrix space. This saving concerns the labelled basis only and is independent of the coefficient savings. Thus for $k\ge3$ we save at least $r-3+2\ge7$.

For $k=2$ the all-zero restriction case cannot occur. Vanishing of the restriction implies the differential of every cubic minor vanishes on $P$ at $F_i$: normalize $F_i$ to the identity two-block with remaining entries zero and expand the minors to first order, using the zero complementary block. Equivalently this follows by row and column changes, which mix minors linearly. A plane cubic singular at three coordinate points must be a multiple of the product of the coordinates, and a fourth point with all coordinates nonzero forces that multiple to vanish if the cubic passes through it. The four labelled points have these properties. This contradicts the chosen nonzero minor. The saving $2r-3$ suffices, since $v(2)-(2r-3)=3(2S+c-6-2r)\le0$.

## P consists of matrices of rank at most k

Fix $F_1$ in normalized form with identity $k$-block. Every $G\in P$ has block form
$$
 G=\begin{pmatrix}A&Q\\R&0\end{pmatrix},\qquad R A^j Q=0\quad (j\ge0).
$$
Indeed expand the Schur complement of $F_1+tG$ at $t=0$. Neither $Q$ nor $R$ vanishes identically on $P$: otherwise all the rank-$k$ labelled matrices have a fixed row or column space, so all the $y_i$ or all the $x_i$ lie in the same proper subspace, impossible for generic pairs as $r>b$. We may accordingly use a general basis $G,H$ modulo $F_1$ with both blocks nonzero. For computing dimensions of the labelled choices $F_2,F_3$, it suffices to cover them by finitely many invertible changes of the ordered pair: among four distinct directions in the two-dimensional coefficient space at most two are bad.

For $k\ge3$, put $U=\sum_{j\ge0}\operatorname{im} A^j Q$. Its dimension $u$ is between $1$ and $k-1$, it is invariant under $A$, and $R$ kills it. Counting $U$, then $A,Q,R$ gives at most
$$
 u(k-u)+k^2-u(k-u)+u(b-k)+(a-k)(k-u)
 =ak+u(b-a)\le a+(k-1)b
$$
parameters per matrix. The saving on the two matrices is at least $2[(k-1)(a-k)+b-k]\ge6$.

For $k=2$ use the entire pencil $G(w)=w_1F_2+w_2F_3$, with corresponding blocks $A(w),Q(w),R(w)$. For general $w$, $Q(w)$ has rank one and image equal to $\ker R(w)$. This image cannot be a fixed line $\ell$: otherwise $R(w)$ kills $\ell$, $A(w)$ preserves $\ell$ by $RAQ=0$, and $\operatorname{im} Q(w)\subset\ell$ for all $w$ by linearity. All matrices of $P$ then send the same codimension-one subspace $\ell\oplus\mathbb C^{b-2}$ into the same line $\ell\oplus0$ on the output side. For a rank-two member its image must contain that line, forcing all $x_i$ into a fixed hyperplane.

Two rank-one members of the $Q$ pencil with independent images must have proportional row factors, since their sum has rank at most one. Thus $Q(w)=Tw\otimes q$ for fixed projective row $[q]$ and an invertible $2\times2$ matrix $T$, costing $b-3+4$ parameters after chart normalization. In coordinates $z=Tw$, $R(w)z=0$ implies each row is a multiple of $(-z_2,z_1)$, costing $a-2$ parameters. Finally $\det[z,A(w)z]=0$ by $RAQ=0$. This gives four independent linear conditions on the eight coefficients: the two entries of $A(w)z$ can be arbitrary binary quadratics, and multiplying them by $z_1,-z_2$ and adding spans all binary cubics. Thus the labelled pair costs at most $(b-3+4)+(a-2)+4=S+3$ parameters, a saving of $3S-11$.

Here $r\le2(S-4)$, so $c\le r-1\le2S-9\le3S-18$ for $S\ge9$. For $S=8$, $a=b=4$ and $r\le8$ forces $c\le6=3S-18$. Therefore
$$
 v(2)-(3S-11)=3(S+c)-4r-10\le c-3S+18\le0 .
$$
This exhausts the alternatives. Every incidence considered has negative relative dimension, contradicting the generic nonzero kernel with $\dim P=3$.
