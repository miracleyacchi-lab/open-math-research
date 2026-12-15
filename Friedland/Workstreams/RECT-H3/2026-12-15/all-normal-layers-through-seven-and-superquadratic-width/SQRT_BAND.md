# Radial remainder gluing throughout the square-root deficit band

**M.** In the strict rectangular H3 range suppose $a\ge5$, $b\ge4a$, $1\le d=E-L$, $d^2\le b$. Then the ordinary critical tangent map is surjective and gives the original integer grid. No bound on $d$ in terms of $a$ alone. This is a new uniform consequence of earlier actual common-normal and bilinear receiver proofs, not a reproof of their geometry.

Set $E=kd+e$, $0\le e<d$. The exact Gale budget is $(r-c)E\ge rd$. As in the low-$d$ junction note, an injective $r-c$-row Gale system on the actual norms $K_i$ suffices. If $e=0$, divide into indicator groups of at most $k$ labels, possible by budget, and use the full-normal-sums theorem to get injectivity. This includes $d=1$. If $d=2$ and $e=1$, the disjoint remainder-line proof in the low-$d$ junction applies: since $k=(a+b-1)/2$, $k+2\le b$ follows from $b\ge4a$, and $r\ge2k+2$ follows from $r=ab-a-b$ and $a\ge5,b\ge20$.

For the remaining cases $d\ge3$. Here $d\le b-2$, $u=\min(a-3,b-d-1)\ge2$, $k\ge d$ by $E\ge b\ge d^2$. Also
$$
 1+\frac23 E\le1+\frac23(5b/4+\sqrt b-2)\le b.
$$
The last inequality is $4\sqrt b\le b+2$, true at $b\ge20$.

If $e=1$, apply [remainder-one receiver dominance](https://github.com/miracleyacchi-lab/open-math-research/blob/f365461f461b6ee9371d49c8a32fa70b0e8183e0/Friedland/Research/2026-12-06/receiver-dominance-period/PROOF.md). Its capacity is $k+1+k\lceil(d-1)/k\rceil=2k+1\le1+2E/3\le b$; also $k\ge3$.

If $2\le e<d$, set $d-e=qe+h$, $0\le h<e$. Apply [bilinear nonannihilation gluing](https://github.com/miracleyacchi-lab/open-math-research/blob/f365461f461b6ee9371d49c8a32fa70b0e8183e0/Friedland/Research/2026-12-07/bilinear-nonannihilation-gale/PROOF.md), using its $L=k$ and $D=E$. Its two rank requirements hold: $ku\ge e$, and $B_{\rm there}=k\ge e+h-1$ when $h>0$ since $u\ge2$. The capacity requirement follows from
$$
 k+1+k(q+\mathbf1_{h>0})=1+k\lceil d/e\rceil
 \le1+2E/3\le b,
$$
using $\lceil d/e\rceil\le\lceil d/2\rceil\le2d/3$. Its budget is the given Gale one. Therefore the full ordinary tangent rank follows in all cases; interpolate a full minor of degree at most $2abc$ on $\{0,\ldots,2abc\}$ coordinatewise.

This includes arbitrarily growing first-layer negative deficits at fixed $a=5,6$, with $b,c$ unbounded. It does not claim closure of deficits $d>\sqrt b$ at those fixed $a$.

## Removing the aspect condition for \(b\ge4000\)

For \(b\ge4000\), this conclusion in fact holds for every strict H3
with \(1\le d,\ d^2\le b\). The case \(a=4\) is known. If \(b\ge4a\),
apply the theorem just proved. Otherwise \(a> b/4\ge1000\).
The exact floor formula gives
\[
 c>\frac{ab}{1+(d+1)/L}-L .
\]
Since \(b<4a,\ d\le\sqrt b,\ L\ge2a-2\),
\((d+1)/L<.04\); thus \(c>.96ab-(a+b)\).
Consequently \(ac/b^2>.96 a^2/b-a(a+b)/b^2> .24a-2>50\).
Apply the archived LINEAR_50 theorem, which holds for \(a\ge1000\).
This removes a shape restriction from the original implication, not
from the general H3 problem. In particular for every fixed \(d\) the
uncovered set is finite, bounded by \(b<\max(4000,d^2)\).
