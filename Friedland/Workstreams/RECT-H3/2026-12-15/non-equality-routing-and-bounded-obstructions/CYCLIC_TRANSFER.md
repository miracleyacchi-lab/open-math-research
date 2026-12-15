# One additional low cross donor and cyclic global assembly

This is a corollary of the single-, multiple- and unbounded-negative proofs including the constant/varying-ratio argument. Suppose
\[
 s\ge2,\quad t=s+1,\quad f(s)<E<f(t),\qquad
 J=tL-E=t(t-1)+\delta,\quad \delta=f(t)-E\ge1,\qquad J<L .
\]
Write $W=s(s-1)$ and $m=\lceil(L-J)/J\rceil\ge1$. Then a positive group $S$ of size $s$ is filled by $m$ disjoint negative groups of size $t$ and the ordinary crosses of one distinct group of size $s$, all disjoint from $S$. In fact, the rank with any positive number $l$ of negative groups and one extra group of size $s$ is
\[
 \min(\kappa_s,\ lJ+W),\qquad \kappa_s=L-J+W.
\]
For $l>m$ it suffices to retain $m$. The statement concerns any such collection that exists among the actual labels.

**Proof for $1\le l\le m$.** The arguments of [the adjacent transfer theorem](ADJACENT_TRANSFER.md) apply after including one cross-only group in the fixed labels. The precise changes to the numerical hypotheses are checked below. The inequality $l\le m$ gives $L\ge lJ+1$. Also $2t\le a+1$ as there, and $2t=a+1$ would imply $\delta>b/2+(t-2)/2$; in particular $L<2J$, so it arises only for $l=1$.

If $l=1$ and $\kappa_s\le J$, use the single-negative theorem without any other crosses. Otherwise $\kappa_s>J$ implies $a+b\ge t^2+t+1+2\delta$, hence $b\ge3t-2=2s+t$ since $t^2-5t+7>0$. Both rectangles are independent after projection and the available unassigned count $N=r-2s-t$ satisfies $N-\delta=(a-t)(b-t)-2s\ge 2s^2-2s\ge0$. Apply the single-negative theorem including the extra crosses.

Now $l\ge2$ and $a+b\ge l(t^2-t+\delta)+3$. This implies the earlier adjacent inequality (7) with $m=l$, since its right side after adding $2t$ is smaller by $(t-1)(t-2)$. For $t\ge4$, the new inequality implies $b\ge lt+2s$ because $l(t^2-3t+1)\ge4t-7$. All projected second vectors of the senders are independent. If $t=3$ and $a\le7$, then $b\ge7l-4\ge3l+4$, giving the same conclusion. If $t=3$ and $a\ge8$, the other rectangle test applies: $2t\le a-s$ and
$(a-s)(b-s)\ge 6(7l-1)/2\ge9l+4$
since $2b\ge7l+3$.

For $l=2$ the same minimum-rank estimate from (7) as in the adjacent proof applies. For all $l\ge3$ the number of exterior pairs is now $N=(a-t)(b-t)+2-t+\delta-lt$. To verify $N\ge4a-6$ we need
$(a-t)(b-t-4)\ge lt+5t-8-\delta$.
For $t\ge4$ the left side is at least $t(lt+t-6)$ using $a\ge2t$ and $b\ge lt+2s$, sufficient since $lt(t-1)+t^2-11t+9>0$. For $t=3$ it is at least $3(7l-11)/2\ge3l+6$, also sufficient.

Relative to the same $l$ negative donors without the extra group, $N$ decreases by $s$ but $C$ increases by $s(s-1)$. Thus $N-\kappa_s+C$, used in (3) and the varying-ratio estimate, increases by $s(s-2)\ge0$. The second inequality in (3) also improves. No other rank estimate deteriorates: the extra rectangle belongs to $F$, and its radial diagonals were already charged among the fixed-label conditions on every lift. The same incidence proofs therefore give the asserted full-capacity rank.

**Global corollary.** Let $u=tc-r$, $v=c-u$. If $v\ge mu$ then full H3 holds. Indeed $uL=cJ-\sigma$ and $0\le\sigma<L+c$. Since $c>b\ge L/2$ and $J\ge7$, we get $u>c(J-1)/L-1>2$. Use $u$ low and $v$ high groups since $us+vt=r$. Assign $m$ private high donors to each low receiver. The low groups also send their own crosses to the next low group cyclically. This is an actual one-outgoing-edge construction, so it glues without any reuse of the same relation on different target slices. High groups are already full, and each low group receives $mJ+W\ge\kappa_s$. In particular if $L/J$ is integral, $v\ge mu$ follows from $uL\le cJ$, independently of perfection or rounding. The local construction retains all third-axis arms; the original grid witness follows by a nonzero full minor as usual.
