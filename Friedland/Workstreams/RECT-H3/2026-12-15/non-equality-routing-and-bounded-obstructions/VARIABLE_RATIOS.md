# Uniform unbounded negative-donor theorem with no additional arithmetic gates

This is a strengthening of [the preceding unbounded-donor proof](UNBOUNDED_DONORS.md). Assume $m\ge2$, $s\ge1$, $\kappa_s>0>\kappa_t$, and all $m$ negative donors have common size $t$. The only additional conditions needed here are
\[
 t\ge5,\qquad 2t\le a+1,\qquad s+mt\le b .
\]
Then the exact simultaneous transfer rank is $\min(\kappa_s,m(tL-E))$. In particular this applies to every adjacent strict non-equality pair $f(s)<E<f(s+1)$ with $t=s+1\ge5$ and $s+mt\le b$. It does not assert that every global allocation has such a shape.

Use $\delta=-\kappa_t$, $N=r-s-mt$, $C=mt(t-1)$, $d=a-2t\ge-1$ and $g=a-t$. The rectangle independence holds since $s<t$ and $s+t\le a$; inequalities (3) of the multiple-negative proof hold unchanged. The exceptional cases below will use its minimum-rank route. For later use,
\[
 f(a/2)-E\ge \frac{a(a^2/2-3a/2+b+1)}{2(a+2b-1)}>a/4
\]
since $a^2-4a+3>0$. Thus $\delta>a/4$ if $d=0$, while $\delta>b/2+(t-2)/2$ if $d=-1$, by $f(t)-f(a/2)=b/2-3/4$ in that case.

If $m=2$ use the multiple-negative proof: indeed
\[
 r-2(a+b-2)=(a-t-2)(b-t-2)-3t+\delta\ge0 .
\]
For $d\ge1$ the product is at least $(t-1)^2$, and for $d=0,-1$ it is at least $(t-2)(t-1),(t-3)(t-1)$ respectively by $b\ge2t+1$; use the preceding $\delta$ bounds and $t\ge5$. Also if $(m,t,d)=(3,5,1)$, then
$r-3(a+b-3)=(a-t-3)(b-t-3)-5t+\delta\ge3\cdot8-25+1=0$
since $b\ge16$. Set these cases aside.

Now $m\ge3$, $a\ge9$, $b\ge16$, and $N\ge r-b>a(b+1)/3-b\ge4a-6$. If $\delta>N$, the single-negative theorem with the remaining ordinary crosses suffices by (3). Assume $\delta\le N$. Apply the exterior-label argument in the preceding unbounded-donor proof, up to (6), using the same projective bundle, the rank-four quadratic observation and the same fixed generic first factors. The independent case proves the desired bound directly and the minimal dependence size $h=1$ is excluded. In the remaining case $2\le h\le m$ consider (6). The coefficients $\alpha_{1,\ell},\ldots,\alpha_{h,\ell}$ are nonzero at every exterior label; $\alpha_{0,\ell}$ may be zero.

**Constant ratios.** If all ratios $\alpha_{i,\ell}/\alpha_{1,\ell}$, $1\le i\le h$, are constant in $\ell$, a fixed combination of the $G_i$ evaluates everywhere among the exterior labels proportionally to $F$. The quadratic observation and rank at least two for $F$ show that the combination is a scalar multiple of $F$ globally. Thus $F$ and $G_1,\ldots,G_{h-1}$ are independent and $G_h$ lies in their span. The proper-span count of the multiple-negative proof now applies with $h-1$ basis lifts: the $N$ second factors cost $h$ each by their evaluation rank, without invoking the minimum-rank condition. More explicitly, count $F$, the $h$ coefficients of $G_h$, and the other $h-2$ basis lifts, leaving one basis lift prescribed on two groups. Using (3), the relative dimension after projectivization is at most
\[
 (N+\kappa_s-C)+h+(h-2)(N-1)+N-(\kappa_s-C+2)-1-hN=-1 .
\]
This case is excluded.

**Varying ratios.** Otherwise some ratio, say $\alpha_{1,\ell}/\alpha_{2,\ell}$, is nonconstant. By symmetry of the exterior labels its values are pairwise distinct: equality at any fixed pair of labels is a closed condition on the rank chart of (6), hence either generic for all such pairs or absent generically for all. The weighted evaluation spaces of $U_1,U_2$ in the preceding proof intersect in dimension at most one. Indeed two independent common words would give $M_1=\mu L_1$, $M_2=\mu L_2$ by the same quadratic argument, forcing a constant ratio on all exterior positions where $L_1$ is nonzero. There are at least two such positions by general position and $N\ge4a-6$.

Choose $2g-1$ exterior positions where the sum of these weighted image spaces has rank $2g-1$, by a maximal minor. Each individual space still has dimension $g$, since any $g$ exterior first factors together with the donor's $t$ first factors span $A$. Their restricted intersection thus has dimension exactly one. Following the same two-lift parameter count, charge $h(2g-1)$ projective coefficients; the remaining freedom of $G_1,G_2$ is at most $b-2t$. The relative projective dimension is at most
\[
 N+\kappa_s-C+(h-2)(N-\delta)+h(2g-1)+(b-2t)-1-hN=-1-\Delta
\]
where
\[
 \Delta=(d-1)(b-2t)-2t+f(s)-s+(m-2)t(t-2)-h(2g-1-\delta).
\]
Using $f(s)-s\ge L-1$, $h\le m$ and $2g-2>0$ gives
\[
 \Delta\ge d(b-2t+1-2m)+(m-2)(t^2-4t+2)-2t+1+h(\delta-1).
\]
For $d=-1$ this right hand side is
$-b+2m+(m-2)(t^2-4t+2)+h(\delta-1)>0$
by the bound on $\delta$ above. For $d\ge0$, $b\ge mt+1$ gives the further bound
\[
 \Delta\ge d((m-2)(t-2)-2)+(m-2)(t^2-4t+2)-2t+1+h(\delta-1).
\]
For $m\ge4,t\ge5$ it is nonnegative, as already $2t^2-10t+5>0$. For $m=3,t\ge6$ it is nonnegative since $t^2-6t+3>0$. For $m=3,t=5$ it is at least $d-2+h(\delta-1)$: this is nonnegative if $d\ge2$ and also if $d=0$ by $\delta>a/4$; $d=1$ was already settled. Thus no dependent stratum occurs, proving the theorem.

The preceding proof's global example $(12,b,7b/5)$ remains valid. This stronger result does not need a bound on $a$ in terms of $t^2$, or a numerical upper bound on the number of donors in terms of $a$.
