# Disjoint remainder-one lines and the low-$d$ junction

**M.** Under $a\ge10^6$, $a^2/120\le b\le9a^2/20$, the ordinary H3 tangent conclusion holds for $1\le d=E-L<200$. The only new geometric step needed here is a disjointness argument for $d=2$, $E$ odd. This note uses the pinned earlier matrix-normal and Gale results in Friedland/Research; the local symbols there differ. Set $h=r-c$ and $E=kd+e$ with $0\le e<d$. The budget is
$$
 hE-rd=\sigma\ge0.
$$
For $r$ actual generic pair marks the space $W$ of dual matrices through the radials has dimension $E$, and $K_i$ of matrices separately killing the own pair has dimension $d$. A full-row-rank $h$-by-$r$ matrix $\Gamma$ whose map
$$
 \bigoplus_i K_i\to W^h,\qquad (G_i)_i\mapsto(\sum_i\Gamma_{\alpha i}G_i)_\alpha
$$
is injective suffices. Indeed take the third vectors to be the images of the standard basis in the quotient of $\mathbb C^r$ by the row space. A trilinear annihilator of the actual tangents gives a map on that quotient with values in $W$, taking those vectors to members of $K_i$ and satisfying all rows, hence zero. The nonvanishing condition is open and one can also take all third vectors nonzero. This explains the genuine geometric content of the Gale assignment.

If $e=0$ (including $d=1$), group the $r$ labels into $h$ nonempty sets of at most $k$ labels each, possible by budget and $h\le r$. Take their indicator rows. Each set has direct normal sum by the theorem and all-width corollary of 2026-12-04/full-normal-sums-gale-period/PROOF.md. Thus assume $e>0$.

## Two-dimensional normals, odd $E$

Here $d=2$, $E=2k+1=a+b$. In fact the following argument works whenever $4\le a\le b$, $d=2$, $E=2k+1$, $k+2\le b$, $r\ge2k+2$, with the same budget. Every $k$ normals have direct sum, and every $k+1$ span $W$, by the same normal-sum theorem. For a fixed $i$ and a $k$-subset $I$ of the other labels, write
$$
 \ell_{i,I}=K_i\cap\sum_{j\in I} K_j .
$$
It is a line, the $i$-component of the unique relation up to scaling on $\{i\}\cup I$.

We claim that for any disjoint $k$-sets $I,J$ avoiding $i$ one has $\ell_{i,I}\ne\ell_{i,J}$ generically. Otherwise by permutation symmetry the opposite equality holds for every disjoint pair. This makes the line independent of the set: two sets differing by one element have a common disjoint $k$-set since $r-1\ge2k+1$, and single-element changes connect every two sets.

To contradict this, prescribe a common set $C$ of $k-1$ labels outside $i$, and two extra distinct labels $u,v$. Their union with $i$ uses $k+2\le b$ labels. Use sections 2 and 3 of 2026-12-04/multiple-cut-gale/PROOF.md: these normals are independently choosable general two-planes in fixed enlarged spaces $T_j$ in a common $W$, each of dimension $t=2+\min(a-3,b-3)\ge3$, with any $l$ enlarged spaces spanning dimension $\min(tl,E)$. Rank-open statements witnessed there apply to the actual generic configuration. In particular for generic cuts the sum $W_C=\sum_{j\in C}K_j$ is direct, the image of $K_i$ in $W/W_C$ has dimension two, and each of $T_u,T_v$ projects onto that three-dimensional quotient. For the last assertion use linear Hall–Rado with two copies per label of $C$ and three of $u$ or $v$; every subfamily spans at least its number of copies, by the enlarged sum formula and $2(k-1)+3=E$. For $K_i$ use two copies instead. These open conditions on the core cuts hold simultaneously. Keeping these cuts and $K_i$ fixed, general independent cuts in $T_u,T_v$ now project to independently general two-planes in the three-space. Their intersections with the image of $K_i$ are distinct lines generically. This property is open on the direct-sum and expected-rank loci, so it holds for actual generic pairs. Hence $\ell_{i,C\cup\{u\}}\ne\ell_{i,C\cup\{v\}}$, the desired contradiction. The graph construction is not being invoked on all $2k+1$ labels simultaneously.

If $r\le hk$ use ordinary indicator rows as before. Otherwise let $f=r-hk$. Then $2f\le h$ by budget. Take $f$ source sets of size $k+1$ and $h-f$ other sets of size $k$, pairing each source to a different receiver among the latter. Start with indicator rows. For each source choose one of its labels $i$ and add a coefficient one in its receiver row on that label. The rows remain independent, e.g. by restriction first to labels outside the sources, then to source sets. A kernel tuple has its source coefficients in the unique relation line there. The receiver equation forces its $i$-component also to belong to the receiver sum, impossible for a nonzero source relation by the distinct-lines result. Each source therefore vanishes, and then all remaining direct groups vanish. This proves the injectivity.

## Remaining low deficits by earlier results

Let $3\le d<200$. In this range $k=\lfloor E/d\rfloor>d^2$ and $b\ge300a$; these follow immediately from $a\ge10^6,\ b\ge a^2/120$. If $e=1$, invoke 2026-12-06/receiver-dominance-period/PROOF.md with its $L=k$, since $k+1+k\lceil(d-1)/k\rceil=2k+1\le b$ by $d\ge3$ and $E\le b+a+197$.

If $2\le e<d$, write $d-e=qe+j$, $0\le j<e$. Apply 2026-12-06/multi-receiver-fractional-gale/PROOF.md with its $L=k$: we have $e\le\min(a-3,b-d-1)$ and $ej<d^2<k$. Its capacity condition holds because
$$
 k+1+(q+\mathbf1_{j>0})k
 =1+\lceil d/e\rceil k
 \le1+(2/3)E\le b .
$$
Indeed $\lceil d/e\rceil\le\lceil d/2\rceil\le2d/3$ for every $d\ge3$. All cited initial budget conditions hold. This gives the required actual tangent rank. For every branch a full minor of total degree at most $2abc$ is nonzero, and coordinatewise interpolation yields a witness in the original integer grid $\{0,\ldots,2abc\}$.

**Junction.** With the independent extension for $D\ge20/\sqrt a$ and the aggregate shadow theorem for $D<20/\sqrt a,\ d\ge200$, this covers $1\le d\le L-3$ in the stated aspect strip. The layers $d=0,L-2,L-1$ use the previous positive/equality results. This is not a claim for all aspects or all H3 formats.
