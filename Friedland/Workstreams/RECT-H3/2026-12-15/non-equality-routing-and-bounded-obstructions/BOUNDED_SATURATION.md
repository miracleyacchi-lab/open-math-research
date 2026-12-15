# Saturated bounded spans: exclusion for $d\le c$ and $k\ge7$

Continue the [bounded Macaulay argument](../all-equality-and-negative-transfer/BOUNDED_MACAULAY.md), in particular (1) and (4) there. We write $\mathscr D$ for the swept pair variety, $H$ for its bilinear annihilator, $d=\dim H$, and
$$
 K=\frac{k(k+1)}2,\quad \lambda=\frac{2k+1}3,\quad D_0=K-k+1,\quad
 S=a+b,\quad L=S-2.
$$
**Theorem.** Every generic bounded obstruction with $k\ge7$ has $d>c$ and hence $p=c$. There is no restriction on $p$ in the argument. This does not exclude a proper inclusion $P\subsetneq H$ with $p=c$, or nonbounded spans.

## 1. Saturating the span

For $p<c$ we already know $H=P$. In the other case fix a general hyperplane $C'\subset C$; its dimension is at least $k+1$ as $c>b\ge k+1$. By the projection argument in §2 of the Macaulay note, the restriction $T|_{C'}$ still sweeps $\mathscr D$. At a general $T$ the fiber of $\mathcal T\to\operatorname{Hom}(C',A^*\otimes B^*)$ is smooth locally of dimension $d$: its tangent kernel is exactly $\ell\otimes H$ by (1), where $\ell$ cuts out $C'$. This uses generic smoothness over the image in characteristic zero. Every nearby general $T'$ in the fiber has the same swept variety, by inclusion and equality of the dimensions of irreducible swept varieties on this open. Hence $T'-T\in\ell\otimes H$. The fiber therefore contains a dense open of the affine space $T+\ell\otimes H$. Evaluation at any fixed $z$ outside $C'$ shows that $H$ has upper rank $k$, and that the pairs swept by all its rank-$k$ matrices have closure exactly $\mathscr D$: for general $G=T'z\in H$ all its kernel pairs belong to $\mathscr D$, and the reverse inclusion is immediate from $P\subseteq H$.

At each mark the map $G\mapsto(Gy_i,x_i^tG)$ on $H$ has rank at most $k$ by the same Schur isotropy as for $P$. Consequently
$$
 \nu\ge cd-rk.                                                        \tag{5}
$$
Indeed all maps $C\to H$ automatically satisfy the radial conditions and the remaining constraints at each mark cost at most $k$. We may take the marks independently general on $X_T$ at a general $T$: the original incidence fiber is nonempty open there in $X_T^r$. For this assertion every tuple on $X_T$ is critical for $T$ because $P\subset H$; the open imposes only the generic configuration and labelled-rank conditions.

## 2. A flag bound for $d$

Let $R_i=\operatorname{row} F_i$, $v=\dim(R_i+R_j)-k$ for $i\ne j$, and use $u$ for the transposed column step. Both are positive since the individual marked vectors span. Write $X$ for the projection closure of $\mathscr D$ in $\mathbb P A$, $L_i=H^t x_i\subseteq R_i$, $f=\dim L_i$, $q=k-f$. The inclusion follows by rank tangent at $F_i$. Then $X$ has codimension $q$: consider the bundle of left null vectors over the open rank-$k$ locus of $\mathbb P H$. A fiber over a general $x$ is open in a projective space of dimension $d-f-1$.

Write $\widehat T_i$ for the tangent space to the affine cone over $X$ at $x_i$. For every $G\in H$ with $G^tx_i=0$ one has $G^t\widehat T_i\subseteq L_i$ by differentiating the rank bound $f$ for $x\mapsto (H\to B^*,\,G\mapsto G^tx)$ along $X$. For $s\ge q+1$ and every $i\le s$, the span of $x_1,\ldots,x_s$ together with $\widehat T_i$ fills $A$, since $q$ further independent general points of the nondegenerate $X$ span the quotient. Thus after imposing $G^tx_j=0$ for $1\le j\le s$ we have $\operatorname{im} G^t\subseteq\bigcap_{j\le s}L_j$. The next row costs at most $\dim\bigcap_{j\le s+1}L_j$ further conditions.

The intersections have dimensions depending only on the number of labels, dropping by at least one until zero: if a step stabilizes, the current intersection is contained in every other $L_i$, whereas $\bigcap_i L_i=0$ since $L_i\subset y_i^\perp$. The pair intersection has dimension at most $k-v$. Charging at most $f$ for each of the first $q+1$ rows and continuing until the $x_i$ span gives
$$
 d\le (k-f+1)f+\binom{(f-v)_++1}{2}.                              \tag{6}
$$
The transpose applies as well. In particular $d\le K$ for $v\ge1$, and $d\le D_0$ for $\max(u,v)\ge2$: substitute $v=1$ or $2$ respectively, then maximize the integer quadratic on $1\le f\le k$.

When $u=v=1$, the joint column and row supports each have dimension $k+1$. Indeed a pair of row spaces intersects in a hyperplane; all pair intersections with a fixed $R_i$ span $R_i$ since they contain $x_j^t F_i$ for $j\ne i$. By symmetry any two such hyperplanes span $R_i$. Hence every other $R_i$ lies in $R_1+R_2$. Transpose for the columns.

## 3. The two scalar tests

The Macaulay inequality (4) simplifies to
$$
 2kr+\nu \le B+(c-\lambda)d,\qquad B=K(S-\lambda).                 \tag{7}
$$
In the exceptional support case $u=v=1$ we can instead take
$$
 B=K(S-\lambda)-\delta(S-2k-2),\quad \delta=K-k-1 .
$$
To see this, choose the two joint supports at cost $(k+1)(S-2k-2)$, then use the same tangent upper bound and Macaulay calculation inside the supports of dimensions $k+1,k+1$. The compressed swept projections still span both factors. The bilinear annihilator still has dimension $d$: $H$ vanishes on every common left kernel vector paired with any right vector in the sweep, whose span is $B$'s ambient factor, and similarly on the other side. Thus $H$ itself is supported there, and the compressed sweep is precisely the projection of the original kernel bundles. The tangent upper bound for fixed supports needs only containment in the annihilator of their swept triples, not equality (1) for the compressed format.

By (5), (7), and $\nu>0$, necessarily
$$
 kr(1+\lambda/c)< B,\qquad 2kr< B+(c-\lambda)d.                     \tag{8}
$$
Assume $d\le c$ and put $D=D_0$ in the ordinary case and $D=K$ in the exceptional support case. Replacing $r$ by $abc/(L+c)$, the first inequality implies
$$
 c<C_*=\frac{BL-kab\lambda}{kab-B},\qquad
 T_*=\frac{kab-B}{L-\lambda}>0,\qquad C_*+\lambda=B/T_*.
$$
Here $kab>B$ follows from $a,b\ge k+1$. The second inequality requires
$$
 F(c):=\frac{2kabc}{L+c}-B-(c-\lambda)\min(c,D)<0.
$$
Since $F$ is concave on each side of $D$, it suffices to check $b+1$, $C_*$, and $D$ if interior.

## 4. The upper endpoint

Write $B_0=K(S-\lambda)$, $b'=S-k-1\ge k+1$, $t=S-2k-2$. Since $ab\ge(k+1)b'$, in the ordinary case
$$
 T_*\ge T_0(b')=K\,\frac{3b'-k-2}{3b'+k-4}.
$$
For $b'>(k^2+4)/3$ this exceeds $D_0$. In the exceptional case $T_*\ge T_0+\delta t/(L-\lambda)$, which exceeds $K$ in the same range: $\delta t>2K(k-1)/3$ there, since $(k^2+4)/3-k-1\ge 2k(k-1)/(3(k-2))$ for $k\ge7$.

For $k+1\le b'\le(k^2+4)/3$, put
$$
 Q(b')=T_0(b')(T_0(b')+\lambda)-K(b'+k+1-\lambda).
$$
It is concave there: $T_0=K(1-2(k-1)/(3b'+k-4))$ stays above $K/2$, so both $T_0$ and its square are concave. With $x=k-7$, its endpoint values satisfy
$$
\begin{aligned}
 \tfrac{12(4k-1)^2}K Q(k+1)&=3672+10314x+3918x^2+528x^3+24x^4,\\
 12 Q((k^2+4)/3)&=184+458x+167x^2+22x^3+x^4 .
\end{aligned}
$$
Thus $T_*(T_*+\lambda)>B$, so $C_*<T_*$ in this range. Together the two ranges give $T_*>\min(C_*,D)$. At the upper endpoint $F(C_*)=(C_*-\lambda)(T_*-\min(C_*,D))>0$.

## 5. The lower endpoint

First take the ordinary case. At $c=b+1$, $F$ is concave in $a$, so check $a=b$ and $a=k+1$. Multiply $F$ by $6(a+2b-1)$. Put $x=k-7$, $y=b-k-1$, and
$P_0=912+689x+128x^2+7x^3$. At $a=b$ even replacing $\min(b+1,D_0)$ by $b+1$ gives
$$
 P_0+(1758+917x+135x^2+6x^3)y+(720+240x+18x^2)y^2+(66+12x)y^3.
$$
At $a=k+1$ in the range $b\le D_0-1$ the result is
$$
 P_0+(1638+925x+146x^2+7x^3)y+(42+56x+6x^2)y^2-12y^3.
$$
Its minimum on that interval is at an endpoint since its derivative has exactly one positive zero, a maximum. The left endpoint is positive, and the right is covered by the expression for $b\ge D_0-1$ with $z=b-D_0+1$:
$$
 2940+3731x+1572x^2+304x^3+28x^4+x^5+
 (1644+838x+142x^2+8x^3)z+(72+12x)z^2.
$$
For the exceptional case the smaller $B$ compensates the higher cap whenever $b+1>D_0$. Indeed $\delta\ge2(k-1)$ and $b\ge D_0\ge2k+3$ give $\delta t\ge(k-1)(b+1-\lambda)$. The same endpoint argument also holds for real $b$ between $D_0-1$ and $D_0$, since $D_0-1\ge2k+3$.

## 6. The possible interior corner

Assume $b+1<D<C_*$. By §4 then $T_*>D$, so $B=(C_*+\lambda)T_*>D(D+\lambda)$ and $S>S_0:=\lambda+D(D+\lambda)/K$. At $S=S_0$ the lower bound on $T_*$ from §4 exceeds $D$ for **every** admissible product $ab$: indeed $S_0-k-1>(k^2+4)/3$ follows by evaluating $Q$ at $(k^2+4)/3$, where $T_0=D_0\le D$. At this $S_0$, $B\le D(D+\lambda)$, not necessarily equal in the exceptional case. To avoid any sign issue use the actual threshold $S_1\ge S_0$ defined by $B(S_1)=D(D+\lambda)$, as $B$ is increasing and affine in $S$. Then $S>S_1$. At $S_1$ we have $kab=B+(L-\lambda)T_*>D(D+L)$, so $F(D)>0$ there.

For fixed $S$ with $k+1\le a,b\le D-1$ the smallest possible product is $(k+1)(S-k-1)$ up to $S=D+k$, then $(D-1)(S-D+1)$ through $S=2D-2$. On each interval substituting this product makes $F(D)$ concave in $S$: the nonaffine term is a positive multiple of $(S-u)/(S+D-2)$ for $u=k+1$ or $D-1$. It suffices to check $S_1$, the joining point if interior, and $2D-2$. The latter two correspond to $b=D-1$, already checked in §5. This proves positivity at the corner, completing the contradiction to (8).

Thus **$k\ge7$ forces $p=c<d$** in the bounded branch. The all-rank flag and scalar tests themselves do not assume $k\ge7$.
