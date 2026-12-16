# Separately marked groups: a direct upper-flank proof in ten rows

**M+C.** Let $a=10$, $b\ge65$, $L=b+8$, $b<c<(a-1)(b-1)$ and $c\ge2L-5$. The actual critical tangent rank is $abc$ and the bounded integer witness exists. This is an alternative proof if the ten-row projection argument is used elsewhere. Its record lemma is independent of any projection to a smaller quotient.

Inputs under Friedland/Workstreams/RECT-H3/2026-12-16 at e4a9da0519249347ba7059daf27d2121e06b2634: first-gap-and-widthfree-third/{MARKED,THIRD}.md and five-rows-and-third-width/HIGHER.md, with their dependencies. Use their notation $E=ab-\lceil abc/(L+c)\rceil,\ Q=E/L,\ u=Q-1,\ U=L/(c-L)$.

## 1. Record lemma

For $a=10$, $k=6$, $b\ge24$ and
$$
                  3b+18\le E\le 7b/2+6
$$
the full-domain joint record of MARKED §1 is dominant.

Use disjoint groups of columns, of types $(n,H,s)$ (width, quotient dimension, number of marks). Take six copies of $(4,15,1)$ and $E-3b-18$ copies of $(2,7,0)$, filling remaining columns with $(1,3,0)$. These counts are nonnegative by the stated conditions and have total quotient dimension $E$. Each mark is on its own first-axis coordinate among the first six and the first column of its group. Take $an-H-s$ generic additional radial products independently inside each group. Their group quotients, including the marks in their kernels, are in direct sum. Vary the unmarked products in the entire ambient space, along with the quotient basis and the permitted domain changes fixing the crosses.

For clarity the exact test for this more general grouping is given here. Use MARKED §2, its equations (2)–(3). They split into ordered group pairs because the source second factors have disjoint supports and the target is a direct sum of quotient spaces, with each marked domain spanned by coordinate cells. A source of type $(n,H,s)$ has matrix $A$ with rows its non-mark products, and a target of type $(m,G,t)$ has quotient matrix $F$ (rows forming a basis of the nullspace of all its product rows including its mark if present). Write $\beta_\nu$ for the $G$-coordinate covector of source product $x_\nu\otimes y_\nu$ in this target. Define
$$
 T_{iu}=\sum_\nu A_{\nu,(i,u)}\beta_\nu,\qquad
 V_v=F(e_v\otimes Y_{\rm target})+
    \begin{cases}
     F(X\otimes y_{\rm mark})&\text{if the target contains mark }v,\\
     0&\text{otherwise}.
    \end{cases}
$$
For each unmarked source column $u$, impose $T_{iu}=0$ for $i>k$ and $T_{iu}V_i=0$ for $i\le k$. For a marked source column $u$ with mark $v$, impose $T_{iu}V_v=0$ for $i>k$; there is no condition on a crossed cell. The marked diagonal covectors are determined by cancellation, as in MARKED. Also impose $\beta_\nu F(x_\nu\otimes Y_{\rm target})=0$ for each $\nu$, and $\beta_\nu F(X\otimes y_\nu)=0$ only if source and target are the same group. Distinct marked groups use different mark rows, equivalent to rows 1 and 2 by relabeling.

**C.** The companion marked_fan.mjs uses arithmetic modulo 1009. It checks independence of products in each source and target including marks, writes $J$ for a row basis of the kernel of the transpose of $A$ restricted to the cells with vector equations, and checks its row count $kn-H+s(a-k-1)$. Thus $\beta=J^\mathsf{T}Z$. The remaining equations have full column rank in $Z$ in all twelve systems (nine ordered pairs of distinct groups, three self tests). Run `node marked_fan.mjs > out; cmp out marked_fan.log`. Output columns are $a,k,n,H,s,m,G,t$, same-group flag, seed, column and row counts, nullity. Every seed is 1; the script gives all products explicitly by a linear congruence. Its largest generator product is below $2^{47}$; other arithmetic uses reduced entries with fewer than 2000 summands per dot product, all exact in binary64. The peak system has 180 columns.

Nonsingular pivot charts and minors lift from these integer data to characteristic zero. For every fixed finite number of groups the individual nonempty opens intersect in the irreducible product of their parameter spaces. The self test uses the same data in the source and target, not two samples. This gives a surjective differential of the full-domain map by MARKED §2 and proves the lemma.

## 2. Application

Take $E>3b$ by THIRD. We have $1.67<u\le7/3,\ U\le1+5/(L-5)<1.074$ and $E\le10bL/(3L-5)<7b/2+6$. For $E\ge3b+18$ use the lemma with $k=6$. For $E\le3b+17$ use $k=5$ and HIGHER §3 with reserve zero: $h=4,\ p_0=7,\ T=\lfloor(b-5)/4\rfloor\ge15$, so $(a-p_0)T\ge45$. In this latter case $Q\le3-7/L$ and $U\le1+6/L$.

Now $E\le(k+1)(b-1)$ and $k\ge Q+1+\max(U,1/u)$ in both cases. For large contacts $u/U-1\ge .8(u-1)>(a+k-3)(u^2-1)/L$ using $13(10/3)/73<.8$. For $k=5$ the discounted count is at least $5\cdot57/61>4.5\ge Q^2/u$, using $2<Q<3$; for $k=6$ it is at least $5.5>10/3+1+1/1.67\ge Q^2/u$. Thus HIGHER §2 excludes both kinds of defect. This is the actual tangent-rank conclusion; interpolation on $\{0,\ldots,2abc\}$ of a nonzero integer maximal tangent minor of degree at most $2abc$ gives the bounded witness.
