# Concentrating the remaining small residuals, including one

Use the notation, dependencies and several-exception cluster proof of the companion multicast manuscript. **For $s\ge60$, every $1\le Y<20$ is also covered.** In particular after this addendum its criterion $Y^2+2WY\le(\lfloor s/2\rfloor-1)LW$ suffices with no lower bound on $Y$ besides positivity. This is an integer allocation proof with the same genuine columns and local geometry.

Put $\kappa=W+Y$. If $L\le2\kappa$, the small-bin theorem NEGATIVE_BEYOND applies since $q=1$ and $J-R=L-2Y\le2W$. Take $L>2\kappa$, and $v=\lceil cY/L\rceil$ exceptions as in the multicast proof. We use $v$ active clusters with one exception each, but do **not** require all owners to lie in such clusters.

Allocate total residual $cY$ in amounts $b_j=L$ on the first $v-1$ clusters and $b_v=cY-(v-1)L\in[1,L]$. In each active cluster put $\lfloor b_j/\kappa\rfloor$ owners of residual $\kappa$, hence ordinary demand zero. For $d_j=b_j\bmod\kappa>0$ add one partial owner of residual $d_j$ and ordinary demand $\kappa-d_j$. Every remaining owner is an inactive singleton cluster with **no exception**, ordinary demand $\kappa$, residual zero. This fits:
\[
 v/c<(Y+2)/L<0.003,\qquad
 \#\mathrm{active\ owners}\le cY/\kappa+v<0.009c,
\]
using $c>L/2$, $L>2\kappa$, $W\ge3540$. Moreover $\sum d_j\le cY/2$: if $v=1$ we have $cY>\kappa$ and at least one full residual, while if $v\ge2$ the full residuals total at least $2(v-1)\kappa\ge v\kappa>\sum d_j$. The ordinary demands sum to exactly $cW$. Thus the odd demands are even in number; reserve one shared unit per pair and reduce each odd demand by one. Each cluster has at most one positive adjusted list and at most one endpoint. Let $B$ be the number of pairs; templates consist of $B$ short ones of length $W-2$ plus a shared unit, and $c-B$ full ones of length $W$.

**Chains absorbing the shortfalls.** For $Y$ even use full templates for this stage, setting $T=W$ and $\rho=Y$. For $Y$ odd use short templates, setting $T=W-2$ and $\rho=Y+1$. Each inactive singleton has adjusted list $T+\rho$. For each positive adjusted partial list $p<T$, start a chain. Fill that list from one length-$T$ template and give the remaining $x=T-p$ to a fresh inactive singleton. Its remaining list is $T+\rho-x$. If below $T$, make this the next list in the same chain, with shortfall $x-\rho$; otherwise stop. Each chain starts with shortfall at most $d_j$, because $Y\ge1$ and at most one unit was subtracted. Thus the number of templates and fresh inactive owners used is bounded by
\[
 \sum_j d_j/\rho+v \ \le\ cY/(2\rho)+v .
\]
For even $Y$ this is below $0.503c$ and $B\le v/2$. For odd $Y$ it is below $0.478c$ while $B\ge0.991c/2$. So both the distinct owners and the chosen template type exist in sufficient numbers, including for $Y=1$.

All remaining positive lists are at least $W-2$. Concatenate them and tile by the remaining templates, placing short ones first. Every template reaches at most two lists: three would require at least $2+(W-2)+2>W$ units. Each cluster is touched by at most four ordinary templates: one possible prior piece and at most three in the tiling since its list is at most $W+19$. For even $Y$ place untouched inactive lists first, enough that all the short templates avoid every endpoint cluster. For odd $Y$, match endpoint clusters to the two copies of each short template avoiding its ordinary targets. A selection involving at most $B-1$ templates collectively permits at least $2B-2$ endpoints, and the entire set permits all since no endpoint is touched by more than four ordinary templates and $B>4$. This is Hall's criterion. For both parities the actual source assignment of the multicast proof applies with $K=L/W+1$ since $6K+9<c$. In particular $K$ bounds the number of owners in each cluster.

For the active clusters apply sections 3–5 of that proof with $m=1$, $K\le L/20+1$, and at most four ordinary sources per cluster. The total residual on one cluster is $b_j\le L$ and the proof never required every owner residual to equal $Y$. For an inactive singleton, the same fixed-label calculation gives exactly $N+d_i=N$ parameters before the exterior tests, since $d_i=0$. Generic exterior radial pairs alone kill its matrix, including after normalized specialization if paired. Clean shared units between either type of cluster therefore work without modification. All simultaneous opens, divided differences, original arms and grid interpolation are as in the multicast theorem.

**Combined conclusion.** In the entire strict negative region for $s\ge60$, the sole sufficient inequality
\[
 Y^2+2WY\le(\lfloor s/2\rfloor-1)LW
\]
now gives H3, in particular for all $L\le(\lfloor s/2\rfloor-3)W$. This does not settle larger $Y$ outside the proved regions or arbitrary small $s$.


## Lowering the small-\(Y\) threshold from 20 to 17

In the small-\(Y\) part of MULTICAST the same proof works for \(s\ge60,\ 17\le Y<W\), with no further gate on \(L\). Here \(Y=E-sL\) and \(W=s(s-1)\). If \(L\le2W+2Y\), use the same already proved small-bin fallback. Otherwise retain the single-exception clusters \(m=1\) and put \(K=L/Y+1\).

There are at least nine clusters, since \(\lceil cY/L\rceil>Y/2\). This is sufficient for the four non-endpoint clusters used when one or two shared units are needed. The inequality \((h-1)(Y-1)>W\) in the odd-demand allocation remains valid. Hall's bound \(8K+11\le8L/17+19<L/2<c\) follows from \(L>s(s+1)\ge3660\).

For the exterior-label estimate, \(r-N\le(2L/Y+7)s+4\) and \(2aK\le4ab/Y+L+2\), using \(2a\le L+2\) and \(L\le2b\). Since \(r>ab/3\) and \(ab/L>1.86s\), it follows that
\[
 \frac{N-2aK}{L}>
 (1/3-4/Y)1.86s-2s/Y-\frac{7s+6}{L}-1
 \ge \frac{11s}{170}-\frac{7s+6}{s(s+1)}-1>2 .
\]
The middle comparison uses \(Y\ge17\), and the last is checked at \(s=60\) and improves. Thus \(N>L+2aK+b\) holds as required for \(m=1\); all remaining rank inequalities and the projected local dimensions are unchanged. The grid conclusion follows from the same actual tangent columns. No assertion for \(Y<17\) at arbitrary \(L\) is made.
