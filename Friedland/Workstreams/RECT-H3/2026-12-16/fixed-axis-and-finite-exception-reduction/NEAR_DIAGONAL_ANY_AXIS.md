## Addendum: eliminating the lower bound on the first axis in the asymptotic sector

**M.** For *all* strict long-third sequences with $b\to\infty$ and $(a+t)/b\to0$, H3 holds eventually, including bounded first axes and every gap parity. Equivalently there is an absolute $B_0$ such that H3 holds if $b\ge B_0(a+t)$, with no other size gate. For $a\ge200000$ the preceding arguments give $B_0=100000$ on that range. The overall assertion here uses a finite-set compactness argument over the remaining first axes; it does not impose a cutoff in the theorem on $a$.

The complete $a=4$ result is 2026-12-15/omitted-label-and-gale-displacement/LEDGER.md and its cited four-row proofs, and G49B is 2026-12-15/singleton-polynomial-bins-and-divisible-closure/PROOF.md, at d6821a71cef472c5a9c4ca1e2e92311cf0ad2d69 in the same workstream. Suppose there were a sequence of counterexamples with $(a+t)/b\to0$. By the previous sector theorem and the four-row result we may pass to a subsequence of one fixed $5\le a<200000$. If $t$ stays bounded on a subsequence, the four-consecutive-owners width criterion applies. Thus we need only consider $t\to\infty$, $t=o(b)$.

Use $m=\lfloor R/a\rfloor$, $h=R-am$, $D=2m-b$, $y=t-2D$. Then $m\sim b/2$, $D\sim t/2$, $D\to\infty$, and $D=o(m)$. If $h=0$, use G49B. If $R=\lceil a(2b+t)/4\rceil$, apply the four-consecutive-owners proof since $b\ge3t+8$ eventually. Otherwise $R<a(2b+t)/4$ by the critical formula, hence $y>4h/a$.

### Bounded owner offsets with two adjacent sizes at nonadjacent senders

Set $k=0$ for $h\le a/2$, and $k=1$ otherwise. We construct bounded integers $u_i$ with sum $h$. Their cyclic adjacent sums $s_i=u_i+u_{i+1}$ satisfy
$$ (s_0,s_1,s_2,s_3)=(k,k+1,k,k+1),\qquad
s_i+s_j\le a+y-4\quad(i\ne j). \tag{8}$$
For odd $a$, distribute $2h-4k-2$ on the remaining $a-4$ entries of $s$ equally to within one. Then $\sum s_i=2h$ is even. The recurrence $u_{i+1}=s_i-u_i$ has an integer cyclic solution because its closing equation is twice $u_0$ equal to an alternating sum of the same parity as $\sum s_i$. For even $a$, distribute $h-2k$ on the remaining even entries of $s$ and $h-2k-2$ on the remaining odd entries, each list equally to within one. The alternating sum is zero, so the recurrence closes with $u_0=0$. In both cases $\sum u_i=h$, and the entries are bounded independently of $b,t$ for fixed $a$.

For clarity on the second inequality in (8):
- For odd $a$, all entries are at most two: when $k=1$, $2h-6\le2(a-4)$; when $k=0$, $2h-2\le a-3\le2(a-4)$. Thus $a\ge7$ suffices. At $a=5$ the two largest entries have sum $2,3,4,4$ for $h=1,2,3,4$, respectively, and the required bounds follow from $y>4h/5$.
- For even $a\ge8$, $k=0$ gives entries at most two since $h/(a/2-2)\le2$; $k=1$ gives entries at most three, and $y\ge3$. At $a=6$, the two remaining entries are $h-2k,h-2k-2$, so for $h=1,2,3,4,5$ the two largest sums are $2,3,4,4,5$. All are at most $2+y$.

Take $M_i=m+u_i$ and the Hamilton full edges of §1; $d_i=D+s_i$ and $\ell_g=t-D+a-2-s_{g-1}$. For each allowed partial edge $i\to g$, $g\ne i,i+1$ implies $i\ne g-1$, so $\ell_g-d_i=a+y-2-s_{g-1}-s_i\ge2$ by (8). We have $\ell_g=O(t)=o(m)$, $d_i\to\infty$, and all $M_i\ge K_g$ for large $b$ because $D\to\infty$.

### Exact integer correction without tiny positive label groups

As in §4 let $x_g$ be the raw demands and $X_g$ those demands with $\sigma$ added to one target. Uniformly in the finitely many positions, $X_g=mD+O_a(m)$: this follows from the equal-mean demand identity of §4, bounded offsets, $\sigma=O(b)$, and $t=o(b)$. In particular all demands are positive. Initially divide the $M_i$ labels of each donor equally to within one over its $a-2$ allowed targets. Each count is $m/(a-2)+O_a(1)$. Each target sees exactly $a-2$ donors and their weighted total is $mD+O_a(m)$. Write $e_g$ for the signed difference of desired and initial weighted amounts. Then $\sum_g e_g=0$ and all $e_g=O_a(m)$.

Put $d_0'=D+k$. For each target solve
$$ d_0'v_g+(d_0'+1)w_g=e_g,\qquad \sum_g v_g=\sum_g w_g=0 $$
over the integers. Take $w_g$ initially the least nonnegative residue of $e_g$ modulo $d_0'$. Their sum is divisible by $d_0'$ and less than $a d_0'$. Subtract $d_0'$ from an appropriate number of distinct entries to make their sum zero. Then $v_g$ is forced, integral and sums to zero. We have $w_g=O(D)$ and $v_g=O_a(m/D+D)$, both $o(m)$.

Implement the changes $v_g$ on the pair of donors $0,2$, both with packet size $d_0'$. Each target is accessible to at least one of this pair since their forbidden pairs of targets are disjoint. There is also a target accessible to both since $a\ge5$. Assign each signed change to one accessible donor; transfer the resulting row imbalance between the two donors on that common target, preserving its total change. The row sums are now unchanged, and all variations are $o(m)$ since $a$ is fixed. Implement $w_g$ analogously on donors $1,3$, both with packet size $d_0'+1$. Thus every edge count is still $m/(a-2)+o(m)$ and is eventually at least $3\ell_g$. The weighted demands are met exactly. The genuine Hamilton-chain and clustered-slope proof of §§1–3 therefore gives H3, a contradiction.

This establishes the sequential statement. If no absolute $B_0$ existed, choosing a counterexample for each $b\ge n(a+t)$ as $n\to\infty$ would contradict that statement. This is a uniform asymptotic theorem, not a claim of coverage when $(a+t)/b$ stays bounded away from zero.
