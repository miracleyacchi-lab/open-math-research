# Nine- and ten-row interior replay

**M+C.** Take $a=9,10$, $65\le b<600$, $1\le t=c-(a+b-2)\le3b/4$, $E=ab-\lceil abc/(a+b+c-2)\rceil>3b$. The integers below certify genuine rank gates at every format except three explicit triples. Their ranks are a separate computation, not inferred here. Use GATES (**Exact mixed and repeated gates**), the companion nine-through-twenty-four proof §4 and its frozen SECTOR and CUBEROOT inputs. All counts in this note are exact **scalar** checks.

## 1. First pass

The JavaScript selection repeats GATES with two minor variants.

* In §2.3 sort regular group supplement counts increasingly and group label counts decreasingly. For each cardinality $s$ use the smallest possible supplement sum $v_s$ and largest possible load $w_s$, even if different subsets realize them. This is sufficient: each subset contains at least $v_s$ general supplement directions, so one may project away exactly $v_s$ of them for its rank test. The stronger bound with $w_s$ covers every required load. Once $v_s\ge K$ all larger subsets fill. As in GATES, if the smallest single supplement already saturates no further checks are necessary.
* In §3 for mixed source $u$ and secondary $g=u+3$ with deficient core $p_u-d_u+r_u<K_g$, use the proof of §4 of the nine-through-twenty-four paper when
$$
 p_u\ge2d_u,\quad K_g-p_u+d_u-r_u\le d_{u+1}+1,\quad p_{u+1}\ge\ell_g.
$$
In particular the missing middle dimension is at most the per-label size of the primary core; no numerical bound of 17 is needed. The primary regular rows fill the quotient by this secondary core span. The projected images of the two derivative planes are jointly general since their domains are disjoint, and the full projected map is onto since $M_u-d_u+r_u=K_{u+1}+r_u\ge K_g$. None of these assertions requires $b\ge600$: the three exact checks replace the large-width estimates. For the optional smaller-$k$ symmetric endpoint in GATES §3.3 the indicated $k$ axes still miss the marked space by $p_u\ge2d_u+k$; the same prescribed-axis argument there applies.

The charged fallback tries both gates with the slack placed on positive increments as in SEVEN §5. Search cutoffs never assert failure of the underlying geometry. The loop takes each $b$ in order and stops at $E\le3b$ by monotonicity; there are 133,014 inputs on each axis, 159 and 136 respectively passed on to the second stage. All products lie far within $2^{53}$ with only small-denominator floors and ceilings as in GATES.

## 2. Independent verification of residual integer deliveries

Pipe the JavaScript output into the companion Python program without optimization. Its **check** function does not rely on the completeness of either the candidate generator or the small stored list. At each positive result it verifies the following gate. Use owner counts $M_i$, quotient widths $K_i=b-M_i$, full neighbor $i+1$, $d_i=M_i-K_{i+1}$, $\ell_g=c-M_g-M_{g-1}$, $N_g=R-M_g-M_{g-1}$. The owner sum is $R$ and $0<M_i<b,\ \min M_i\ge\max K_g,\ 0\le d_i<\min K_g,\ \ell_g>0$. The integer entries $P_{ig}$ are nonnegative, vanish at $g=i,i+1$ and have row sums at most $M_i$. A positive group has $p=P_{ig}\ge n=d_i+1\ge2$.

At receiver $g$ put $K=K_g,\ \ell=\ell_g$. A short group $p<\ell$ uses $n$ private middle coordinates, where its $pn$ tests are independent by the elementary linear-velocity test with distinct third slots. Their total width $k$ must not exceed $K$. A group $p=\ell$ fills $n$ full private coordinates by the same proof. A group $p>\ell$ is required to satisfy $p(\ell-n)\ge3\ell$, giving $p\ge\lceil pn/\ell\rceil+3$, so it participates in private/fractional pooling by CUBEROOT. The tested condition is
$$
 \sum_{p<\ell}pn+\min\left(\sum_{p\ge\ell}pn,(K-k)\ell\right)+N_g-\sum p\ \ge K\ell .
$$
It suffices by SECTOR §§1–3: choose the local coefficient plane supported on its assigned group for a single receiver witness, use common genuine full slopes with separated clusters, and lift through the path over the omitted endpoints. An inactive $d_i=0$ sends no derivatives. Unassigned labels have only the full and ordinary roles; any surplus regular differences can be discarded, keeping their full pivots. The last $N_g-\sum p$ projected ordinary pairs are therefore independent general choices relative to the assigned groups for this single-target rank proof. The nonempty open conditions intersect over all targets, yielding the actual tangent rank and integer witness.

The second stage verifies 152 generated and 7 stored integer allocations for nine rows, 126 generated and 7 stored for ten. The only remaining triples are
$$ (10,65,116),\qquad (10,67,119),\qquad (10,68,122). $$
These three require their own actual rank witnesses. The first pass labels pairs as $[b,t]$; the second pass reports the corresponding $[a,b,c]$. No claim for $t>3b/4$ is made here.
