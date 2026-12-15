# Exact cost of internal-donor packing and a perfect-budget obstruction

**M.** This is an obstruction to one sufficient construction, not a counterexample to Friedland's conjecture. The input is the coordinate-row internal-donor theorem in [the pinned proof](https://github.com/miracleyacchi-lab/open-math-research/blob/e4a9da0519249347ba7059daf27d2121e06b2634/Friedland/Workstreams/RECT-H3/2026-12-16/internal-donor-row-plane-packing/PROOF.md). We allow **all** admissible column widths, arbitrary permitted clusters, row dimensions and external-label sets. Nothing here assumes the cyclic packing heuristic or an upper bound on the number of distinct weights.

## 1. Exact cost

Use strict H3, $L=a+b-2,\ r=\lceil abc/(L+c)\rceil,\ E=ab-r,\ \sigma=rL-cE$. In a column block of width $B\ge1$ take a partition of all $a$ rows with cluster sizes $s_i\ge1$, dimensions $0\le e_i\le\min(s_iB,B+\max(0,s_i-2))$, and row weights $0\le d_u\le B$ summing to $e_i$ in cluster $i$. Put $n_i=s_i B-e_i$, $n=\sum n_i=aB-e$, $e=\sum e_i$, $M=r-n\ge0$, $v_i=n-n_i$. The minimal quotas for zero in the pinned nullity bound are
$$
 t_u=(c-n_i-\lfloor v_i/d_u\rfloor)_+\quad(d_u>0),\qquad
 t_u=0\quad(d_u=0).
$$
Larger quotas cannot rescue an impossible packing: delete arbitrary excess incidences. For each row $u$ in cluster $i$ define
$$
 \lambda_u=
 \begin{cases}
 v_i,& d_u=0,\\
 (v_i\bmod d_u)+d_u(\lfloor v_i/d_u\rfloor-(c-n_i))_+,&d_u>0 .
 \end{cases}
$$
Then identically
$$
 rB+(a-2)n-ec=
 \underbrace{BM-\sum_u d_u t_u}_{\text{unused external capacity}}
 +\sum_i (B+s_i-2-e_i)n_i+\sum_u\lambda_u.                 \tag{1}
$$
Indeed $d_u t_u=d_u(c-n_i)-v_i+\lambda_u$ also at $d_u=0$, and $\sum_i s_i v_i=an-\sum_i s_i n_i$. Substitute and use $M=r-n$. In any feasible plan every term on the right is nonnegative: for a singleton with $e_i=B$ the possibly negative coefficient multiplies $n_i=0$, and every other cluster satisfies $e_i\le B+s_i-2$. Over all blocks $\sum B=b$, $\sum n=r$, $\sum e=E$, so the left sides sum to exactly $\sigma$.

Consequently every feasible block has
$$
 e\le \frac{r+a(a-2)}{a+c-2}\,B.
$$
At $\sigma=0$ this becomes equality in **every** block, with $e/B=E/b$. In particular the width must be a multiple of $b/\gcd(E,b)$.

More generally write $\ell_B=rB+(a-2)n-ec$ for the individual block loss and $g=\gcd(E,b)$. Since $\sigma=(r+a(a-2))b-(a+c-2)E$,
$
 b\ell_B=\sigma B+(a+c-2)(EB-be).
$
Each feasible block satisfies $0\le\ell_B\le\sigma$ by (1), so $|(a+c-2)(EB-be)|\le b\sigma$. The integer $EB-be$ is a multiple of $g$. Consequently if $g(a+c-2)>b\sigma$, the equality $EB=be$ still holds block by block, and the same divisibility restriction on $B$ follows even for positive slack. This step alone does not imply the perfect-budget impossibility at positive slack.

## 2. Primitive perfect budgets

**Theorem.** Suppose $\sigma=0$, $\gcd(E,b)=1$, and $r>c$. A feasible complete internal-donor plan forces $a\mid r$.

By §1 the sole possible block has $B=b,\ e=E,\ n=r,\ M=0$. Thus every minimal quota vanishes and all losses in (1) vanish.

* A cluster with $n_i=0$ must have $s_i=1$ and $d_u=B$: for $s_i\ge2$, $s_iB>B+s_i-2$ since $B=b\ge4$. But $t_u=\lambda_u=0$ then forces $Bc=v_i=r$ by the row identity, impossible since $r\le ab<Bc$ by $c>b\ge a$.
* Each cluster therefore has $n_i>0$ and $e_i=B+s_i-2>0$ by (1). Pick a positive row in it. Its identity is
  $d_u(c-n_i)=r-n_i\ge0$. If $n_i>c$ the signs contradict this; if $n_i=c$ the right side is $r-c>0$. Hence $n_i<c$, and $v_i=r-n_i>0$. No row can have $d_u=0$ since its loss would equal $v_i$.
* Thus every row of a fixed cluster has the same weight $d=(r-n_i)/(c-n_i)>1$. The saturation identity gives
  $(d-1)s_i=B-2$ and $n_i=(B-1)s_i-(B-2)$. Inserting these into $(d-1)(c-n_i)=r-c$ yields
  $$
    \big((B-2)(B-1)+r-c\big)s_i=(B-2)(c+B-2).
  $$
  This fixes $s_i$ independently of $i$, so the integer weight $d$ is the same in every cluster. Consequently $E=ad$ and $r=a(b-d)$, proving the theorem.

## 3. An infinite obstruction

Take $a=51,\ b\ge51,\ b\equiv1\pmod{15},\ \gcd(b,119)=1$, and $c=14b-49$. Infinitely many choices exist, e.g. $b=1+1785j$ for $j\ge1$; a small example is $b=61$. We have $L=b+49$ and
$$
 c-L=13b-98>0,\qquad 50(b-1)-c=36b-1>0.
$$
Thus these are admissible strict long-third formats. Since $L+c=15b$ and $5\mid c$,
$$
 r=17c/5>c,\qquad E=17(b+49)/5,\qquad \sigma=0 .
$$
The gcd is one: any common divisor of $E$ and $b$ divides $17\cdot49$, while $\gcd(b,119)=1$ excludes both primes. We have $L\equiv2\pmod3$ and hence $3\nmid E$; it follows that $51\nmid r$. The theorem rules out **every** internal-donor plan for this family. Moreover $E>3b$, $E/L=17/5$, and $3L<E<4(L-3)$, the latter because $L>20$. This places it in a genuine negative-budget interval rather than an equality layer. No claim of noncoverage by other methods is made; in particular sufficiently large widths are already known by independent theorems.

**O.** The failed architecture treats shared external evaluations by separating whole row planes and imposing its own nullity bound. A different tangent construction, a stronger bound, coupled row evaluations, or another orientation is not excluded by (1).
