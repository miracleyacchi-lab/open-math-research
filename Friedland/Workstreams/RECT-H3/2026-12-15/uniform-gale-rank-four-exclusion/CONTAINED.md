# Bounded-rank branch: no four-dimensional generic Gale obstruction

Work over $\mathbb C$, in the notation of [RANK_THREE.md](../uniform-gale-low-rank-reduction/RANK_THREE.md), with $4\le a\le b<c<(a-1)(b-1)$, $S=a+b$, $L=S-2$, $r=\lceil abc/(L+c)\rceil$, $h=r-c$. Assume that a general point of the projectivized generic Gale kernel has $p=\dim P=4$, that its labelled forms have common matrix rank $k$, and **that every member of $P$ has rank at most $k$**. By the marked-pair bound $2\le k\le a-1$. The radial vectors $x_i$ and $y_i$ span their respective ambient spaces. Any four of the labelled forms constitute a basis of $P$.

The incidence count used below is as follows. Choose $F_1$ with $m=k(S-k)$ parameters and normalize it by a row and column change to $\operatorname{diag}(I_k,0)$, on standard pivot charts. Let $D$ bound the number of parameters for the three further ordered basis matrices, conditional on $F_1$. Add $4(r-4)$ coefficients for the remaining labels, subtract one for common projectivization, and subtract $4h+2kr$ for the Gale and marked-pair equations. Thus
$$
 m+D+4(c-4)\le 2kr                                           \tag{1}
$$
suffices to rule out dominance.

For $G(w)=\sum_{j=2}^4 w_{j-1} F_j$ the Schur identities give
$$
 G(w)=\begin{pmatrix}A(w)&Q(w)\\R(w)&0\end{pmatrix},\qquad
 R(w)A(w)^jQ(w)=0\quad(j\ge0).
$$
Neither $Q$ nor $R$ vanishes identically, for otherwise a common row or column space contradicts spanning. Put
$$
 U(w)=\sum_{j\ge0}\operatorname{im} A(w)^j Q(w),\qquad
 U'(w)=\sum_{j\ge0}\operatorname{im} (A(w)^t)^j R(w)^t .
$$
These are orthogonal for the standard bilinear pairing. Both have positive dimension for general $w$.

## The small-rank mechanism

For $k=2,3$, transpose if necessary so $\dim U(w)=1$ for general $w$. This orientation is maintained until we bound the total count. Thus $Q(w)$ has rank at most one for every $w$. Its general image cannot be a fixed line: the image of a general $tF_1+G(w)$ would contain that line in the first block. This condition is closed on the rank-$k$ locus (use the augmented matrix minors), so the line would belong to the images of all labelled forms, contradicting spanning by the $x_i$. A linear space of rank-at-most-one matrices with varying images has a common row factor: take two with independent images and observe that their sum has rank at most one, then pair any further nonzero one with one of those two. Hence
$$
 Q(w)=Tw\otimes q
$$
for a fixed nonzero row $q$ and linear $T:\mathbb C^3\to\mathbb C^k$.

For general $w,t$, the matrix $tI+A(w)$ is invertible and preserves the line through $Tw$. Thus every right-kernel vector $(y',y'')$ of $tF_1+G(w)$ has
$$
 y'=-(tI+A(w))^{-1}Q(w)y''\in\operatorname{im}T .
$$
Containment of the kernel in a fixed subspace is closed on the rank-$k$ locus (append the annihilating rows). All labelled $y_i$ therefore satisfy this condition, and spanning gives surjectivity of $T$.

In fact $T$ is injective. If $u\in\ker T$, compare $w$ and $w+su$ in $R(w)Tw=0$ and $A(w)Tw\in\mathbb C Tw$ for general $w$. It follows that $R(u)=0$ and $A(u)$ preserves every line, hence is scalar. Thus $G(u)$ is a multiple of $F_1$, forcing $u=0$. This excludes $k=2$. More generally the same reasoning for any $p$ shows that a one-dimensional general $U$ or $U'$ requires $p=k+1$.

For $k=3$, write $z=Tw$. The projective row $[q]$ and $T$ cost $(b-4)+9$ parameters in the chosen orientation. Each row of $R(z)$ satisfies $R(z)z=0$, giving three free skew coefficients per row, or $3(a-3)$ in total. Finally $A(z)z$ is a vector of ternary quadrics proportional to $z$. Such a vector must equal $\lambda(z)z$ for a linear form $\lambda$, by coprimality of the coordinate variables. The map from 27 coefficients of $A$ to the 18 quadratic coefficients is onto, so this leaves $27-18+3=12$. Restoring the original orientation gives
$$
 D\le\max(3a+b+8,a+3b+8)=a+3b+8.
$$
Inequality (1) reduces to $6r\ge4a+6b+4c-17$. By concavity of $6abc/(L+c)-4c$, it suffices to show this function exceeds $4a+6b-18$ at the endpoints $b+1$ and $d=ab-a-b$. At $b+1$ the numerator of the difference is
$$
 6ab(b+1)-(4a+10b-14)(a+2b-1),
$$
increasing in $a$ on $4\le a\le b$ (derivative $\ge 6b^2-20b+18>0$), and equal to $2(2b+1)(b-3)>0$ at $a=4$. At $d$ the difference is
$$
 2(a-4)(b-3)-6+\frac{12d}{ab-2}>0,
$$
as $2d>ab-2$. Integer rounding proves the claim.

## Mixed Schur constraints for $k\ge4$

For a general further generator $G$ with $Q,R$ nonzero, choose $U=\sum_j\operatorname{im}A^jQ$ of dimension $1\le u\le k-1$. Counting $U$ in its Grassmannian, $A$ preserving $U$, $Q$ mapping into $U$ and $R$ killing $U$ costs at most
$$
 u(k-u)+k^2-u(k-u)+u(b-k)+(k-u)(a-k)
 =ak+u(b-a)\le a+(k-1)b=:D_0 .
$$
We may use three generators with nonzero $Q,R$ by fixed invertible changes of their ordered triple. For precision, the open sets for all such constant changes cover the parameter locus (a general basis avoids the two proper subspaces), and finitely many suffice by Noetherianity. This justifies bounding the dimension without adding any change-of-basis parameters.

Fix the first such generator, denoted $G_2$, with blocks $A_2,Q_2,R_2$. For each of $G_3,G_4$ separately, write its blocks $A,Q,R$. The mixed coefficients of the Schur identities for $G_2+sG$ give
$$
 R_2Q+RQ_2=0,\qquad R_2 A Q_2+R_2 A_2 Q+R A_2 Q_2=0 .
$$
These save at least two parameters **per generator** in the preceding count. Indeed, unless $\operatorname{im}Q_2\subset U\subset\ker R_2$, the first equation is nontrivial on the allowed pair $(Q,R)$, and the second is nontrivial in $A$ alone once $(Q,R)$ are fixed. For the latter assertion, if $\operatorname{im}Q_2\not\subset U$, an endomorphism preserving $U$ can send some vector of $\operatorname{im}Q_2$ outside $U$ to any target. Otherwise one may send a nonzero vector of $\operatorname{im}Q_2$ to any vector in $U$, some of which are not killed by $R_2$. In the exceptional case $U$ contains a fixed line and lies in a fixed hyperplane containing that line, costing at least $u(k-u)-(u-1)(k-u-1)=k-1\ge2$. Hence
$$
 D\le 3D_0-4.
$$
In particular this saving also works for $k=3$ and, for arbitrary $p$, the same two-equation argument gives $(p-1)D_0-2(p-2)$ as a bound on the number of parameters for the other generators when $k\ge3$.

Here (1) follows from
$$
 2kr\ge(k+3)a+(4k-3)b-k^2+4c-20.
$$
The right side minus the left side decreases for integers $k\ge4$, since $2r\ge a+4b-9$. To see the latter, take $c=b+1$ in the lower bound on $2r$: the numerator $2ab(b+1)-(a+4b-9)(a+2b-1)$ has derivative in $a$ at least $2b^2-6b+10>0$, and equals $2b^2+2b+16$ at $a=5$.

It remains to show $8r\ge7a+13b+4c-36$. Again use endpoint concavity. At $b+1$ the numerator $8ab(b+1)-(7a+17b-32)(a+2b-1)$ has derivative in $a$ at least $8b^2-37b+39>0$, and at $a=5$ equals $2(3b+1)(b-6)$, nonnegative for $b\ge6$. At $d$ the difference is
$$
 4ab-11a-17b+36+\frac{16d}{ab-2}>-4+8>0 .
$$
For $a=b=5$ replace the left endpoint by $c=7$ (difference $4/3$); at $c=6$, $r=11$ gives equality. This proves (1) and rules out all bounded-rank four-dimensional generic obstructions. It makes no claim about a non-contained $P$ or the higher-dimensional obstruction in general.
