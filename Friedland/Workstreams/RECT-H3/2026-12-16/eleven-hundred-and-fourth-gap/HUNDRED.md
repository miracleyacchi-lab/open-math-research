# Single private donor and the first-axis cutoff 100

**M+C.** With the same hypotheses, notation and frozen dependencies as BALANCED_HESSIAN.md, strict rectangular H3 holds for all $a\ge100$. This extends that proof through $100\le a\le141$. By its input seven-eight-closure we again only need $b<100a$. The following are the only changes to its interval argument.

## 1. A smaller packet threshold with one private donor

Use the negative-budget notation $Y=E-sL>0,\ W=s(s-1)$. For $20\le s<30$ and
$$
          L\le2s(s+1)+1,\qquad L-2Y\le2W                         \tag{1}
$$
we can apply the construction of NEGATIVE_BEYOND without its $s\ge30$ hypothesis. Here $J=L-Y>s(s+1)$, so $J>L/2$ by integrality. In the notation of that manuscript the quotient is $q=1$, the remainder is $R=Y$, and $G=J-R\le2W$. The letter $R$ here is not the critical rank. In particular each low group has at most one private high donor. We verify the new incidence estimates, retaining all actual packet and normalized shared-edge constructions.

Use §§1–3 of NEGATIVE_BEYOND with $T=W-2,\ W\ge380$. The weight construction and the two-piece split need only the subset sums of $2,\ldots,s-1$ with the two exceptional end holes handled by disjoint pairs. We claim each target meets at most **14** ordinary templates, counting the free units. If there is no initial positive residual below $T$ after distributing free units, just tile: $d_i\le W+s(s+1)+1$ since $Y\le s(s+1)$, so $z_i\le3$ and each list touches at most four tiles. Zero lists do not count as active.

Otherwise $G>W$, whence $R<(L-W)/2<W$ by (1). Each list has $d_i\le2W$, $z_i\le2$. We use the tiny-list algorithm of §3. Recall $m$ and $n$ count the bins of the two types, $u=m+n$; $n>0$, $m/n\le(R+3)/(G-3)$ since $J/u<3$. Write $D'=G-W$. For $R\ge16$ the initial excess in each last-list bin is at least
$$
 Y'=R-3-2(R+1)/W\ge .8R,\quad
 \frac{m(D'+1)}{nY'}\le
 \frac{W+1}{2W-3}\frac{R+3}{.8 R}<\frac34 .
$$
For the ratio use that $(G-W+1)/(G-3)$ increases up to $G=2W$. Therefore, by the shortfall accounting in §3, more than $n/4$ last bins stay available. Choosing the least used gives at most $1+4u/n<10$ complementary pieces in any bin, using $u/n\le1+(W+2)/(W-2)$. For $R<16$ a bin initially holds at most $T+18$ so receives at most ten such pieces (each of size at least two); after ten it is below $T$ and can need only one final piece. In either case a bin with at most two complements meets at most four further tiles. A bin with three to nine complements has remaining length at most $2W-6<2T$ and meets at most three further tiles. Including at most two ordinary free units proves the claim.

Thus the greedy placement of shared units works since $p-B\ge u/2>(J-3)/4>28$ (here $B$ is the number of pairs and $p$ the number of templates of NEGATIVE_BEYOND). The forbidden degrees for actual source assignment are at most $10$ and $29$, with sum below $c$. The normalized pair specialization in §5 is unchanged. For the exterior count $N$ there, the critical label count $r$ satisfies
$$
 r-N\le s+(s+1)+14s+3=16s+4\le L-4s
$$
by $L>s(s+1)$ and $s\ge20$. Since $a\ge100\ge3s+2$ the same sum-of-squares rectangle test works; more explicitly the total size is at most $r-N\le L-4s\le2(b-s)$ and each size at most $s+1\le(a-s)/2$. Also $N>ab/2-2b>\max(4a-6,2b+4)$, while $\delta<J<L\le2b$. With at most one private lift there is no varying-ratio relation of size at least two; proportionality is excluded as in §5 by $f(s+1)-E\ge1$. All other fixed-label tests, incidence, genuine divided columns and interpolation of that proof now apply. This proves (1), not just its numerical budgets.

## 2. Sharper interval exits

For $20\le s<30$ and $L\le2s(s+1)+1$, the remaining cases must therefore have $Q<s+1/2-W/L$. For $s\ge30$, BALANCED_HESSIAN §1 actually verified the WIDE_FREE criterion $Y^2+2WY\le(s-20)LW$ (and all smaller $Y<W$). Apply it with $Y<L-s(s+1)$, evaluated at the upper endpoint of $L$: the function
$$
 \frac{(L-s(s+1))(L-s(s+1)+2W)}{L}
$$
is increasing for $L>s(s+1)$ since it is the product of the two increasing nonnegative factors $1-s(s+1)/L$ and $L-s(s+1)+2W$.

In the final submersion exit only, replace the lower old-count fraction $r_*$ by
$$
 r_1=1-\frac{q(1+1/x)}{a_-}-\frac{h+h/G+2}{a_-^2x}.
$$
Indeed the selected count is at most $h+h/G+2$ by BALANCED_HESSIAN §5. Recompute the auxiliary rank test with this fraction and the same positive square-root lower bound. The earlier compressed Hessian bound is unchanged, as are all mixed growth tests.

**C.** Run python3 hundred.py with assertions enabled. In one box the interval $1<Q<2$ is split at $8/5$ (test both $Q<8/5$ and $Q\ge8/5$). The replay verifies 792 boxes: 151 empty, 119 width exits, 56 short-bin exits, 330 submersion exits, 135 mixed-growth exits and the one split. Together with BALANCED_HESSIAN these imply the full critical tangent and integer-grid statements from $a=100$. **O:** Smaller first axes remain for separate arguments. No general H3 or official-checker claim follows from this addendum.

The frozen companion BALANCED_HESSIAN.md is at `141001c10a68f0a6627a01fb447b7a6a893048dd`, `Friedland/Workstreams/RECT-H3/2026-12-16/balanced-hessian-and-third-gap/BALANCED_HESSIAN.md`.
