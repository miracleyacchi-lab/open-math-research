# An extension: no bounded-rank generic obstruction with $p=5$

This continues [the bounded-rank four-dimensional argument](CONTAINED.md), with the same generic Gale setup, over $\mathbb C$. It does not address non-contained five-planes. Let $p=5$ and assume every matrix of $P$ has rank at most the common labelled rank $k$. Write $S=a+b$, $L=S-2$, $d=ab-a-b$ and $m=k(S-k)$. Let $D$ bound the number of parameters for the four further basis forms, conditional on the normalized first one. The required incidence inequality is
$$
 m+D+5(c-5)\le 2kr.                                             \tag{1}
$$
Write $G(w)$ for a general linear combination of the four further basis forms, with blocks $A(w),Q(w),R(w)$ as before, now $w\in\mathbb C^4$. The Schur spaces $U(w),U'(w)$ have general dimensions $u,v\ge1$ and $u+v\le k$.

If $\min(u,v)=1$, the one-dimensional mechanism forces $p=k+1$, hence $k=4$. In the orientation $u=1$, the row $[q]$ and isomorphism $T$ in $Q(w)=Tw\otimes q$ cost $(b-5)+16$. In variables $z=Tw$, $R(z)z=0$ costs at most $6(a-4)$ free parameters, and $A(z)z\parallel z$ leaves $4^3-4\binom52+4=28$ coefficients. Thus $D\le a+6b+15$ after allowing the transpose. This yields the first row of the arithmetic table below. Henceforth $u,v\ge2$, so $k\ge4$. The single-generator invariant-subspace bound is then
$$
 D_0\le 2a+(k-2)b
$$
in either orientation. For $k\ge6$, use $D\le4D_0-6$ from the mixed Schur argument. It remains to improve this for $k=4,5$.

## Two-plane graph derivatives

For $k=4,5$ we can transpose to $u=2$. The planes $U(w)$, for $w$ in the general constant-dimension open, span $\mathbb C^k$ and have zero intersection. Indeed, for general $t,w$ the action of $tI+A(w)$ preserves $U(w)$ invertibly, and $R(w)$ kills $U(w)$. Hence the image of $tF_1+G(w)$ contains the embedded $U(w)$ and the projection of its right kernel onto the first $k$ coordinates lies in $U(w)$. Any common image vector or fixed proper span for these projections would extend by closedness to all labelled rank-$k$ forms and contradict the spanning of $x_i$ or $y_i$.

Consequently two general such planes are disjoint. Otherwise by closedness all pairs on the open would intersect. Take two different ones with common line $\lambda$ and three-dimensional sum $H$. Every plane of the family would contain $\lambda$ or be contained in $H$. The family is irreducible (the map from the open to the Grassmannian is given by the columns of $Q,AQ,\ldots,A^{k-1}Q$ on constant-rank charts), so one alternative would hold throughout. Neither is possible. By the same fixed-change finite-cover argument as before, we may therefore choose generators $G_2,G_3,G_4,G_5$ with nonzero $Q,R$, constant general dimensions, and with $U_j$ disjoint from $U_2$ for $j\ge3$.

Fix $G_2$ and process each $G_j$ independently for an upper bound. After choosing $U_j$ in the single-generator count, use
$$
 \mathbb C^k=U_2\oplus U_j\oplus Z,\qquad \dim Z=k-4.
$$
For $G_2+sG_j$, the corresponding plane is locally the graph of $sX+O(s^2)$ over $U_2$ into $U_j\oplus Z$, using the constant-rank chart. Write $\pi$ for projection along $U_2$, and let $\bar A_2$ be the induced map of $A_2$ on the quotient by $U_2$. Differentiating containment of the image of $Q$, annihilation by $R$, and invariance by $A$, respectively, gives
$$
 Q_j=XQ_2,\qquad R_j|_{U_2}=-R_2X,\qquad
 \pi A_j|_{U_2}=X A_2|_{U_2}-\bar A_2X.                       \tag{2}
$$
Here $Q_j$ does take values in $U_j$, so $X_Z Q_2=0$ on the $Z$ projection. Within the single-generator count, (2) specifies $2(b-k)$ parameters of $Q_j$, $2(a-k)$ of $R_j$ and $2(k-2)$ of $A_j$: these blocks are free before (2), since $U_j$ and $U_2$ are disjoint. The cost of $X$ is at most $2(k-2)-(k-4)$ since $Q_2\ne0$. Thus we save at least
$$
 2(a+b-2k)+(k-4)
$$
per further generator. For $k=5$ this already suffices.

When $k=4$, $Z=0$. Use the opposite graph derivative $Y:U_j\to U_2$ for $G_j+sG_2$. With blocks numbered in the decomposition $U_2\oplus U_j$ it gives
$$
 YQ_j=Q_2,\qquad R_2|_{U_j}=-R_jY,\qquad
 (A_2)_{12}=Y(A_j)_{22}-(A_j)_{11}Y .                        \tag{3}
$$
The diagonal blocks of $A_j$ are still free. With $Q_j,R_j$ fixed by (2), the first two equations in (3) allow at most one free parameter for $Y$: differences factor through $U_j/\operatorname{im}Q_j$ into $\ker(R_j|_{U_2})$, each of dimension at most one. If $Y$ has rank two, the last equation has rank four in the two diagonal blocks, saving at least three net. If $Y$ has rank one it is uniquely determined when possible: its image must equal $\operatorname{im}Q_2$ and its row line must be the row space of $R_2|_{U_j}$, with its scale fixed by $YQ_j=Q_2\ne0$. The last equation then has rank three (two matrices with image in a fixed line and two with row in a fixed line, with one-dimensional overlap). Rank zero is impossible. This saves at least three more per generator in all cases.

## Arithmetic for (1)

The preceding bounds yield the following sufficient inequalities, with $S=a+b$:
$$
\begin{array}{c|c|l}
 k & \text{case} & \text{sufficient inequality}\\\hline
 4 & \min(u,v)=1 & 8r\ge 5a+10b+5c-26\\
 4 & u=v=2      & 8r\ge 6a+6b+5c-2\\
 5 & \min(u,v)=2 & 10r\ge 7a+11b+5c+7\\
 k\ge6 & u,v\ge2 & 2kr\ge(k+8)a+(5k-8)b-k^2+5c-31 .
\end{array}
$$
In the final row it is enough to prove the case $k=6$, since $2r\ge a+5b-13$ for $7\le a\le b$. Indeed the numerator $2ab(b+1)-(a+5b-13)(a+2b-1)$ increases with $a$ (derivative at least $2b^2-7b+14$), and at $a=7$ equals $4b^2-4b+36$.

For clarity, the four resulting inequalities have form $2kr\ge \alpha a+\beta b+5c+\gamma$. The real lower bound $2kabc/(L+c)-5c$ is concave in $c\in[b+1,d]$. At the left endpoint the numerator of the difference from $\alpha a+\beta b+\gamma$ is
$$
 N=2kab(b+1)-[\alpha a+(\beta+5)b+\gamma+5](a+2b-1).
$$
In table order the lower bounds for $\partial_a N$ on $k+1\le a\le b$, and the values of $N$ at $a=k+1$, are
$$
\begin{array}{c|c}
 8b^2-27b+26 &10b^2-28b-16\\
 8b^2-27b+3  &18b^2-70b-132\\
 10b^2-34b-5 &28b^2-128b-270\\
 12b^2-71b+76&30b^2-150b-216 .
\end{array}
$$
All derivatives are positive, and the second column is nonnegative except possibly the second row with $a=b=5$ and third row with $a=b=6$. At the right endpoint the differences are, respectively,
$$
 \begin{array}{l}
 3ab-8a-13b+26+16d/(ab-2),\\
 3ab-9a-9b+2+16d/(ab-2),\\
 5ab-12a-16b-7+20d/(ab-2),\\
 7ab-21a-29b+67+24d/(ab-2).
 \end{array}
$$
These are positive away from the same exceptions, by $2d>ab-2$ and monotonicity of their polynomial parts. For row two with $a=b=5$, check $c=6,14,15$ directly ($r=11,16,17$), and use endpoint concavity on $[7,13]$, where the differences at the endpoints are $1/3$ and $17/21$. For row three with $a=b=6$ direct substitution at $c=7$ gives $r=15$ and equality; the real lower bound at $c=8$ has positive difference $5$, so use concavity on $[8,d]$. This proves (1) for every bounded-rank five-dimensional generic obstruction, completing the exclusion.
