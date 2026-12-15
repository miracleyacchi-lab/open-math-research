# Width-free upper strip, with two genuine simultaneous returns

**M.** In the strict rectangular H3 range, put $h=E-L$ as in the Gale-valued scalar transfer manuscript. Every format with
$$
                             b\ge(a-1)h
$$
has full actual tangent rank at $R$ and a bounded integer-grid witness. In particular **every $c\ge(a-2)b$** is covered, with no width cutoff. This is a strip theorem, not a proof at every smaller $c$.

Use the accompanying upper-strip paper, edge addendum and two-offset return paper, referring to them below as U, E and T, respectively. Earlier inputs in Friedland/Workstreams/RECT-H3 at c069511981b6d07b9545068d843f1fb0402af816 are the four-row theorem (2026-12-15/omitted-label-and-gale-displacement/LEDGER.md) and the small-$h$ and axis-sum theorems (2026-12-15/normal-eight-nine-and-coupled-cauchy-modules/PROOF.md and predecessors). In particular all $0\le h\le9$ and all $h\ge9$ with $a+b\ge h^2-2h+2$ are already covered. No new finite computation is used.

## 1. Reduction and nonexceptional offsets

We may take $a\ge5$, $h\ge10$ and $a+b\le(h-1)^2$. Since $b\ge(a-1)h$, this forces $h\ge a+2$. Let $t=b-(a-1)h$.

If $t\ge2$, then $n_0=\lfloor E/a\rfloor-h\ge1$. In E the actual interpolation costs are at most $3(n+1)+h$, **not** $3(n+1)+2h$: the ordinary and disposable tests cost at most $K+2n=h+3n$ or $2n-1$, and the augmented test at most $3(n+1)+h$. Thus for all chosen owners it suffices that
$$
 M\ge (a-1)n_0+(a-2)h-(a-2)\ge3(n_0+a)+h ,
$$
since $n\le n_0+a-1$. The last inequality is $(a-4)n_0+(a-3)h\ge4a-2$, immediate for $a\ge5$, $h\ge10$, $n_0\ge1$. The other uses of width in U were removed in E: an owner with $M\le H$ uses the injective Gale chart, the multi-line high sink when needed has $M>H$, and $2H\ge(a-2)h$ suffices for routing. The tail count $h\ge a-2$ holds. Consequently no separate $\lfloor E/a\rfloor\ge4a$ gate is needed.

## 2. Low charts at both remaining offsets

Suppose $t=0$ or $1$, and write $q=a-2\ge3$. Use the same nominal permutation, hyperplane pencil, ordinary charts and genuine scalar inputs (4) of T §§1–2. In this proof set
$$
 H_0=qh-q+1,\qquad H=\lceil Rh/E\rceil,\qquad c_*=R-H .
$$
This notation uses $H$ for a Gale dimension, not for the contact-plane dimension. As $E(R-c)\ge Rh$, we have $c_*\ge c$ and it is enough to give the actual rank proof at $c_*$ with the same $R$ labels. The identity
$$
 EH_0-Rh=\begin{cases}2h-q(q-1)&(t=0),\\ h-(q^2-1)&(t=1)\end{cases}
$$
and $h\ge a+2=q+4$ show $H=H_0+\epsilon$ with $\epsilon=0$ or $1$. The $2-t$ low targets have $M=qh$ source labels and $h$ coordinates. Each of the $q$ receivers has $M_R=qh-1+t$ labels and $h+1$ coordinates. Thus their nominal cokernel dimensions are
$$
   h(1+\epsilon)\quad\text{and}\quad
   D=(2-t)h-q+1+(h+1)\epsilon ,
$$
respectively. These charts are injective by the ordinary-only tests of T. The extra high target 1 for $t=1$ has kernel dimension $q-1$ when $\epsilon=0$, and is injective when $\epsilon=1$ (then $M=qh+1$, $M-H=q-1$, and the nominal excess $M-(h+1)(M-H)$ equals $h-q+2>0$). All $M-H$ used here are positive: the borderline $q=3,t=0$ necessarily has $\epsilon=0$.

There are $N=(2-t)qh$ free scalars on the low charts. Write $G_f:\mathbb C^N\to\mathbb C^H$ for their genuine first-line input at receiver $f$, given by (4) in T. As there, a stack on $u$ receivers has generic rank $\min(N,uH)$. In fact the proper-subset projections of the coefficient hyperplanes are onto, and on all receivers the same independent-representatives argument applies: $(q-1)H\ge qh$ and $qH\ge N$ still hold since $h\ge q+4$. We may impose at the same time that each low source's Gale block has a full-spark kernel basis matrix on its label rows, meaning any $M-H$ rows are independent. This is a nonempty open for a general block.

When $\epsilon=1$, $qD-N=q(h-q+2)>0$ and $D\le H$ (equivalently $(h+1)(M_R-H)\ge M_R-H$). Choose nonnegative demands at most $D$ per receiver summing to $N$. Every subcollection of receivers has stacked row rank at least the sum of its demands. Hence independent representatives give $N$ independent rows with those counts. The receiver's first-line map onto its cokernel is surjective, so these rows are realizable among its tests by rotating its own disjoint Gale block as in T §4. No returns or reservations are required. This proves the case.

## 3. A stronger unprojected return and a flexible low receiver

Suppose from now on that $\epsilon=0$. For one high return receiver use the notation $P,L'$ of T §3: $P:\mathbb C^H\to\mathbb C^D$ is the first-line cokernel map, and $L':\ker P\to\mathbb C^H$ is the genuine scalar return after the unique nominal solution is used. Its scalar reaches a fixed nonomitted tail direction at a low target. We need not test $P L'$; instead we claim
$$
                          \operatorname{rank}L'\ge h .          \tag{1}
$$
In T's Cauchy specialization use the same $\ell_R=q-2+t$ groups, each with $h$ support labels and the rest nonsupport, with all $D$ extras in the first group. As there, use nonzero weights of sum zero supported on the **first** group's $h$ support labels for $w_*$. Now set the velocity equal to 1 on the support labels of **all** groups, and 0 elsewhere. The output before Gale summation is identically zero on all the supports, since only labels of velocity 1 are weighted. On the nonsupport labels of group $j$ it is a Cauchy matrix with nonzero column weights applied to column $j$ of $X$, independently in these groups. Passing through the Gale block kills precisely the groupwise constants; no nonzero output supported on the nonsupport labels belongs to that kernel. Thus the rank is
$$
                    \min(h,1+D)+\ell_R-1\ \ge h .
$$
For $t=1$ this is $1+D+q-2=h$, and for $t=0$ one has $D\ge h$. The nominal solution parametrization is injective at the witness, and the nonzero $B w_*$ and basis-extension arguments of T still apply. In particular this is a rank statement on a nonempty genuine open, not an extra tangent equation.

Here is the companion flexibility of a low target. Fix its source Gale matrix $\Gamma$ as chosen in §2, its incoming tail direction $e_k$, and **any** prescribed subspace $G\subset\mathbb C^H$ of dimension $g\le h$. Then the low target's first-order nominal compatibility and the incoming term $e_k\otimes G$ together are injective for generic choices of the low nominal array. Indeed the $h$ label-wise coordinate columns of a possible solution belong to $\ker\Gamma$ except at $k$, where they belong to $\Gamma^{-1}G$. These spaces have dimensions $\ell=q-1$ and $\ell+g$, respectively. Their sum of dimensions is $h\ell+g\le qh=M$. Select $\ell+g$ pivot labels for $\Gamma^{-1}G$, then disjoint sets of $\ell$ other labels for each of the other coordinates. These are pivots by full spark. Choosing the ordinary vectors to test the indicated single coordinate at each chosen label gives injectivity. Perturb to nonzero first coordinate and normalize to 1; this preserves the rank. The resulting open intersects the ordinary common-pencil basis-extension open even with the low-source last rows fixed generically: those rows with their single sum relation are already independent modulo the ones row, and the $h-1$ arbitrary low nominal rows can be added by free basis extension, as in T §1. Crucially the low scalar inputs $G_f$ use only those last rows, their velocity weights and $\Gamma$, **not** these adjustable low nominal rows. We do not rotate a low Gale block independently of its original outgoing inputs.

## 4. Two returns suffice

When $t=1$ reserve $q-1$ dimensions at one receiver as in T §2 for the deficient extra high target. Do not make this the return receiver. Write $D_f$ for $D$ except for this one reservation, where it is $D-(q-1)\ge0$. The total unassigned demand is
$$
 J=N-\sum_f D_f=\begin{cases}
 q(q-1)&(t=0),\\
 q^2-1&(t=1).
 \end{cases}
$$
Since $\epsilon=0$ we have $J\le(2-t)h$. Allocate it in amounts $J_f\le h$ to at most $2-t$ distinct unreserved receivers, one for each of the low targets, keeping all other $J_f=0$. The needed capacities hold: $H-D=h\ell_R\ge h$. For $t=0$ the two outgoing return charts use different sources, with different nominal targets, and send to different low targets. Each has at least one remaining high full destination even when $q=3$, as required by the physical construction of T §3. The nominal scaling on each such receiver leaves its own first-line scalar input unchanged. All constructions take place in the same pencil; no new quotient freedom is assumed.

For each receiver use $D_f$ base tests, taking the reserved quotient where necessary. For a return receiver provisionally append $J_f$ scalar tests independent on $\ker P$ from (1), by choosing linear functionals on the return output. Extend their restrictions to $\ker P$ arbitrarily to the full $\mathbb C^H$. The resulting map $B_f$ on the incoming space has full row rank $D_f+J_f$. These extended tests are only used for choosing positions. Under a rotation of the source's Gale block by $g_f^{-1}$ the base test is $P g_f$ and the actual return on its kernel is $g_f^{-1}L'g_f$, using the **same** $g_f$. In particular the additional provisional tests of $B_f g_f$ on that kernel are linear functionals of the genuine return, since one can compose the original output functionals with $g_f$.

As $\sum_f(D_f+J_f)=N$, the stack-rank and independent-representatives argument of §2 realizes $N$ independent rows of $B_f g_f G_f$ by independent choices of these high receiver rotations. After only the base tests, the remaining scalar space has dimension $J$. On it the actual returns together are injective, and each has rank at least its $J_f$, by the independence of the provisional rows.

For one return, use §3 to choose the low nominal rows to detect its $J$-dimensional image. For two returns with amounts $J_1,J_2$, write $T_1,T_2$ for their actual maps on the residual space. The kernel of $T_2$ has dimension at most $J_1$ and is mapped injectively by $T_1$. Choose the first low array so its incoming map modulo nominal values detects $T_1(\ker T_2)$ and has rank at least $J_1$ on the full first image: apply §3 to a $J_1$-plane inside that image containing $T_1(\ker T_2)$. The residual dimension is now at most $J_2$ and $T_2$ is injective there. Choose the second low array by §3 to detect this residual image. This does not require separate choices of an outgoing and an incoming orientation at either low target.

All low scalars therefore vanish. The reserved extra contribution is injective when present, and the remaining nominal variables vanish. The normalized rows and genuine minor limits in U and T now give full tangent span at $c_*$, hence at the requested $c$. Coordinate interpolation of the literal full minor gives the bounded grid witness.

Finally for $c\ge(a-2)b$,
$$
 h=\left\lfloor\frac{abL}{c+L}\right\rfloor-L
 \le\left\lfloor\frac{b^2-(a-2)^2}{(a-1)b+a-2}\right\rfloor
 <\frac b{a-1}.
$$
This proves the announced width-free corollary. It is independent of all first-axis and outer-width cutoffs.
