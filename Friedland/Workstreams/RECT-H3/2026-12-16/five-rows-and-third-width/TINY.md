# Bounded gaps at quadratic width, with a contiguous forbidden list

**M.** Under the strict H3 assumptions and notation of the quadratic-width mixed proof, $a\ge130,\ b\ge a^2,\ 1\le t=c-L\le29$ imply the full critical tangent rank and the H3 grid witness. In particular the two proofs together handle $1\le t\le b/3$ at these dimensions. Use the four-consecutive-owners theorem, G49B, SECTOR §§1–3, the original normalized cubic-root lemma, and the G73 boundary repair in 2026-12-16/boundary-repair-and-million-first-axis/PROOF.md §1 (all at 3036d9ffe739d6f428cc646b8c8020516dc39e04).

## 1. Three consecutive sizes suffice

As always put $R=am+h,\ 0\le h<a,\ D=2m-b,\ y=t-2D$. The four-owner criterion $2b>(at-1)(2a-4+t)$ covers $t=1,2$ whenever it holds; more precisely both gaps are covered by its **rounding identity**. Indeed $e=a(2b+t)-4R\le at(2a-4+t)/(2L+t)$, so $e<1$ at $t=1$ and $e<2$ at $t=2$, the latter even. Thus $e\le0$ in both cases, exactly the identity, and $b\ge3t+8$. For any remaining case we can assume $e=ay-4h>0$ and $h>0$, by the same theorem and the divisible case. We have
$$ y/4-.061<h/a<y/4,\qquad 1\le y\le4,\qquad 0\le D\le14 . $$
Indeed $t(2a-4+t)/(4(2L+t))<.061$ follows from $t\le29$, $b\ge a^2$ and $a\ge130$. At $y=1,2$ we have $D\ge1$. In particular $m\ge b/2\ge65a$.

Use $M_i=m+u_i$ with cyclic indices, $\sum u_i=h$. Let $s_i=u_i+u_{i+1}$ and $d_i=D+s_i$.
* If $y=1$, use a binary word with isolated ones.
* If $y=2$, use a binary word with $\lfloor.21a\rfloor$ nonempty runs of ones and as many runs of zeros.
* If $y=3$, use a binary word with isolated zeros.
* If $y=4$, repeat $(0,2,1,1)$ exactly $\lfloor.217a\rfloor$ times. In the remaining positions use ones except for $a-h$ isolated zeros away from the endpoints. This fits since the remaining length is at least $.132a>2(a-h)+1$.

By counting adjacent sums, the positive sizes are two or three consecutive integers with at least $.20a$ donors each. Indeed in the isolated cases each frequency is at least $.378a$; at $y=2$ with $r_0$ runs they are $a-h-r_0,2r_0,h-r_0$, and at $y=4$ with $r_0$ repeated blocks the counts of sums $1,3$ are $r_0+2(a-h),r_0$ respectively. Let $d_-$ be the least size, namely $D$ for $y=1,2$ and $D+1$ for $y=3,4$. Each target leading size $D+y-s_{g-1}$ is in the same interval of sizes.

## 2. Integer margins

Use full receiver $i+1$, $K_g=b-M_g$, $\ell_g=D+y+a-2-s_{g-1}$, $N_g=R-M_g-M_{g-1}$, and the derivative demands $X_g=K_g\ell_g-N_g+\sigma_g$ with the integer slack distributed to within one. Thus
$$ X_g=m(D+y-s_{g-1})-(D+u_g)\ell_g-h+s_{g-1}+\sigma_g . $$
Here $\ell_g\le a+16$, and $\sigma_g\le(2L+t)/a+1\le(4m+2a+29)/a+1$. Hence
$$ d_--.018(D+2)-.016\le X_g/m\le d_-+2+.033 . $$
The upper bound can use $D+1+.033$ for $y=1$, $D+2+.033$ for $y=2,3$, and $D+3+.033$ for $y=4$, by the actual adjacent sums.

Let $N_d$ be the total count of labels from donors of size $d$. By the standard supply identity
$$ T=\sum_g X_g=\sum_d d N_d,\qquad
 am(D+y/2-.122)\le T\le a(m+2)(D+y/2) . $$
Since $.20am\le N_d\le a(m+2)$, the ideal counts $N_d X_g/T$ lie between $.092m$ and $1.68m$. For the lower bound, when $y\le2$ use $(D-.018(D+2)-.016)/(D+1)\ge.465$ at $D\ge1$; when $y\ge3$ use $(D+1-.018(D+2)-.016)/(D+2)\ge.474$. For the upper bound divide the four sharper upper estimates by $D+y/2-.122$ and use $(m+2)/m\le1.001$.

Round the largest size row if three sizes occur, using floors or ceilings with its row sum preserved. On the second smallest row take at each target the largest integer not exceeding its ideal and congruent to the residual weighted demand modulo $d_-$. Add $d_-$ at distinct targets to restore the row sum, possible because the shortfall is a multiple of $d_-$ by the total identity and is less than $ad_-$. Compute the smallest row by subtraction and division by $d_-$. Its entry errors are at most $d_-+1+(d_-+2)/d_-\le20$, and all row sums are exact. As $m\ge8450$, the integer counts $q_{dg}$ therefore satisfy
$$ .089m\le q_{dg}\le1.7m. $$

## 3. The two omitted targets form a contiguous run

Fix a size with $n\ge.20a\ge26$ donors. On a circle of length $N_d$ take consecutive target intervals of lengths $q_{dg}$ **in the original cyclic order of owners**. Set $p=a+17$, so $4p\le.089m$. Use $n$ provisional starts equally spaced by $N_d/n\in[m,m+2]$. Permit donor $i$ at start $x$ only if the arc
$$ [\,x-2a-p,\ x+2a+m+2+p\,] $$
misses the two forbidden target intervals $i,i+1$. The arc length is at most $1.10m$. At most six starts are excluded by a donor: each forbidden interval blocks an arc of starts of length $\le2.80m$, and the starts are spaced at least $m$. In the opposite direction a single enlarged arc meets at most $1.10/.089+2<15$ consecutive target intervals. Those labels exclude at most 15 donors, **not** twice as many, since each such consecutive run excludes only the run and its immediate predecessor. Hall's condition follows: nonempty sets of size at most $n-6$ see at least $n-6$ starts and larger sets see all since $n-6>15$.

Place the donor intervals consecutively in the matched order. The shift of each start is at most $2n\le2a$, and the lengths are at most $m+2$; all edges at interval distance at most $p$ are permitted. The integer G73 boundary repair now applies. Every donor and target interval has length at least $4p$, there are at least three of each, and each pair has total length less than the circumference. Hence all row and column margins can be realized with each positive edge count at least $p$.

For each cluster of size $P\ge p$ we have $P\ge\ell_g$, $\ell_g-d_i-1\ge3$, and therefore $P-\lceil P(d_i+1)/\ell_g\rceil\ge3$. Also $M_i\ge K_g$ and $1\le d_i\le K_g-2$ for every relevant pair. The original cubic-root rank and SECTOR's simultaneous private-column pooling and true row lifts apply. The resulting nonzero full minor gives the grid witness. This is a uniform proof, with no finite-computation premise.
