# Cyclic carries for nonintegral negative-donor budgets

Use the [adjacent unbounded-negative transfer proof](ADJACENT_TRANSFER.md) and the [constant/varying-ratio argument](VARIABLE_RATIOS.md). This is an actual global construction.

**Theorem.** Let $f(s)<E<f(t)$, $t=s+1$, $s\ge2$, as in the adjacent theorem. Set
\[
 W=s(s-1),\quad \delta=f(t)-E,\quad J=tL-E=t(t-1)+\delta,\quad
 g=\gcd(L,J).
\]
Assume $J<L$, $J\nmid L$, $g$ even, and $g\ge J-W=2s+\delta$. Then the full rectangular H3 assertion holds, **without a perfect-budget hypothesis**.

Write $L=qJ+R$ with $q\ge1$, $0<R<J$. Since $g\le J/2$, one has $J\le2W$ and $0<\delta\le(t-1)(t-4)$, so $t\ge5$. Also $J,\delta$ are even. We have $2t\le a+1$ as before. In fact $2t\le a$ since $2t=a+1$ would give $\delta>b/2+(t-2)/2$ by the uniform refinement, while $J\le W+g$ and $R\ge g\ge2s+\delta$ imply $L\ge J+2s+\delta=t(t-1)+2s+2\delta$, inconsistent with $L=b+2s-1$. Further
\[
 2b\ge L+2\ge qJ+2t+\delta\ge 2qt+6s .
\]
The last difference is $qt(t-3)+(q+1)\delta-4t+6\ge0$ for $t\ge5$, $q\ge1$, $\delta\ge2$. In particular all incoming labels from at most $q$ negative groups and two low groups have jointly independent second factors modulo any target's $s$ second factors.

## Local variant with two partial cross groups

At any low target one may use $l\le q$ full negative groups of size $t$ together with subsets of the ordinary crosses of at most two other low groups of size $s$. Each chosen subset consists of both orders of every chosen unordered pair. Write $P$ for the total number of directed crosses used and $U$ for the total number of labels incident with at least one of these edges. Then $U\le P$ and $U\le2s$. The rank is
\[
 \min(\kappa_s,lJ+P),\qquad \kappa_s=L-J+W .
\]

To verify this, in the single- and multiple-negative proofs put $N=r-s-lt-U$ and $C=lt(t-1)+P$. Before the exterior tests $F$ has exactly $N+\kappa_s-C$ parameters: after quotienting by the $S$ spans the $t$-rectangles and all the indicated diagonal and crossed entries are independent, since there are at most $qt+2s\le b-s$ second vectors, and within any one group at most $t\le a-s$ first vectors. Only incident labels of the low inputs need be counted as fixed. Their radial equations on each $G_i$ are exactly the fixed-pair equations used in the previous proofs. If $l=0$, the remaining $N$ generic independent scalar tests give the result directly. If $l=1$, $N-\delta=(a-t)(b-t)-s-U\ge 3s(s-1)\ge0$; apply the same single-lift incidence. For $l\ge2$, inequality (7) of the adjacent proof holds since $a+b\ge lJ+2$ and $t^2-3t+1>0$. Hence its $l=2$ minimum-rank estimate applies unchanged.

For $l\ge3$, $N\ge4a-6$ because it suffices to have
$(a-t)(b-t-4)\ge lt+6t-9-\delta$,
and the left side is at least $t(lt+2t-7)$ by $b\ge lt+3s$. The resulting lower margin $lt(t-1)+2t^2-13t+10$ is positive. For every $l\ge2$ the key quantity $N-\kappa_s+C$ in (3) and the varying-ratio bound is now larger by $P-U\ge0$ compared with the same $l$ negative donors alone. The other inequality of (3) also improves. Thus the earlier proofs, including the $\delta>N$ shortcut, proper-span exclusion and the exterior-label argument, apply with no weakening. Equivalently, only the prescribed rectangles for $F$ have been replaced by independent sublists of their entries. This proves the claimed rank.

## The carry cycle

Put $u=tc-r$ and $v=c-u$. From $uL=cJ-\sigma$ and $0\le\sigma<L+c$ we have $u\le cJ/L<c$ and $u>c(J-1)/L-1>2$. Place $u$ low groups of size $s$ and $v$ high groups of size $t$, using $r$ distinct actual labels. Index the low groups $0,\ldots,u-1$ cyclically. Set
\[
 x_i=(-iR\bmod J)\in[0,J-1].
\]
Every $x_i$ is an even multiple of $1$, because it is a multiple of the even $g$, and $0\le x_i\le J-g\le W$. Send $W-x_i$ ordered crosses of low group $i$ to low group $i+1$, and its other $x_i$ crosses to $i+2$. The low target $k$ then receives
$P_k=W+x_{k-2}-x_{k-1}$.
Give it
\[
 l_k=\left\lceil\frac{L-J-x_{k-2}+x_{k-1}}{J}\right\rceil
\]
private high groups. These integers are nonnegative and at most $q$: the difference $x_{k-2}-x_{k-1}$ is either $R$ or $R-J$ except when $k-1=0$ cyclically, when it is $x_{u-1}\in[0,J)$. All but possibly this one exceptional quotient are integers. Consequently
\[
 \sum_k l_k=\lceil u(L-J)/J\rceil\le c-u=v.
\]
The first equality uses telescoping of the unrounded numerators; the last inequality is exactly $uL\le cJ$. Every target has $l_kJ+P_k\ge\kappa_s$. Extra high groups may remain unassigned and are already full on their own slices.

## Literal splitting of ordinary crosses

Within each low donor order its $s$ labels by $p=0,\ldots,s-1$. The $2p$ directed crosses between label $p$ and earlier labels constitute one packet. Since $1,\ldots,s-1$ have subset sums covering every integer from $0$ through $W/2$ (inductively adjoining the next integer), choose packets totalling $x_i$ and assign them to the second target, assigning the others to the first. Write $z(p)=e_i+\epsilon\eta^{s-p}e_{\tau(p)}$ for the third factor of label $p$, with $\tau(p)$ the chosen target, arbitrary for $p=0$. In the quotient by the radial arms the difference of the two occurrences of a crossed tensor with $p>p'$ is its tensor product with $z(p)-z(p')$. Divide by $\epsilon\eta^{s-p}$: the result is the desired cross in slice $\tau(p)$ minus $\eta^{p-p'}$ times the same cross in $\tau(p')$. It is regular at zero. This works for both orders and spends each relation exactly once. Negative donors move to their single targets as before and use their full kernels. At $\epsilon=\eta=0$ the regularized columns furnish the verified local maps independently at each receiver. The finitely many local opens on the common actual pair space intersect. A nonzero full minor persists for some finite nonzero parameters, at which the added columns are linear combinations of genuine arms. Hence all slices are filled and the original grid lemma gives the required fixed integer factors.
