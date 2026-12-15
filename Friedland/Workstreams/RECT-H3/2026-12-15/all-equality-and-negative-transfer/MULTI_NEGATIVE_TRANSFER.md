# Several negative donors to one positive slice: simultaneous maximal rank

This extends [the single-negative manuscript](NEGATIVE_TRANSFER.md). Use its notation $V,W,H_i,K_J,L,r,E,f,\kappa$. It proves a simultaneous transfer theorem, not the existence of an allocation for every H3 instance.

## Theorem

Choose a positive target $S$ of size $s\ge1$, $\kappa_s>0$. Take $m\ge2$ disjoint negative groups $T_i$ of sizes $t_i$, with $\delta_i=-\kappa_{t_i}>0$. Let $t=\min_i t_i$ and suppose $t\le\lceil a/2\rceil$. Further disjoint groups $R_j$ of sizes $u_j\ge2$ may contribute just their ordinary crosses. All groups are disjoint from $S$. Suppose:

1. $m\le a-1$ and $r\ge m(a+b-m)$.
2. In the quotient by both $S$ spans, the projected rectangles of all $T_i,R_j$ are independent, of total dimension $\sum_i t_i^2+\sum_j u_j^2$. As in the single-negative paper, this holds if the list $n$ of all sending sizes has $\max n\le a-s$ and $\sum n\le b-s$, or if $2\max n\le a-s$ and $\sum n^2\le(a-s)(b-s)$.

Choose distinct $d_\ell$ within each negative group, and move its third-axis factor by $e_{T_i}+\epsilon d_\ell e_S$. Use distinct coefficients in the same way for each cross-only group. The resulting simultaneous map from the whole relation spaces $D_{T_i}$ and the ordinary ordered crosses of $R_j$ to $V/\sum_{\ell\in S}H_\ell$ has **exact rank**
\[
 \min\bigg(\kappa_s,\ \sum_i(t_i L-E)+\sum_j u_j(u_j-1)\bigg).
\]
In particular this permits unequal negative sizes and does not assume that the extra negative-slack contribution can be prescribed independently of its own crosses.

## Proof

Write $C=\sum_i t_i(t_i-1)+\sum_j u_j(u_j-1)$ and $N=r-s-\sum_i t_i-\sum_j u_j$. The dual annihilator consists of $F\in K_S$, vanishing on the additional $R_j$ rectangles, for which there exist unique $G_i\in W$ satisfying
\[
 G_i-d_\ell F\in K_{\{\ell\}}\qquad(\ell\in T_i).
\]
By the single-negative proof, $F$ vanishes on every $T_i$ rectangle and no $G_i$ is proportional to a nonzero $F$. Fix generic pairs on all named groups first. Prior to the $N$ exterior pair tests, $F$ has $N+\kappa_s-C$ parameters and each $G_i$ at fixed $F$ has at most $[N-\delta_i]_+$, with the same interpretation of inconsistent affine fibers as before.

Two inequalities will be used:
\[
 N\ge\kappa_s-C+2,\quad
 f(t_i+t_j)-E\ge\kappa_s-C+2\quad(i\ne j,\ t_i+t_j\le a). \tag{3}
\]
Indeed $\kappa_s>0$, $\kappa_t<0$ force $s<t$, and $t\ge2$ since $E\ge L$. With $\delta_{\min}=f(t)-E\ge1$, the first left side minus $\kappa_s-C$ is
\[
 ab-2E+f(s)-s+\sum n(n-2)
 \ \ge\ (a-2t)(b-2t)-2t+L-1+2\delta_{\min}.
\]
Here $f(s)-s\ge L-1$ and $\sum n(n-2)\ge2t(t-2)$. For $2t\le a$ the right side is at least $b-3+2\delta_{\min}\ge3$. For $2t=a+1$ it is $a-3+2\delta_{\min}\ge4$ since $a$ is odd and at least five. For the second inequality, $f$ is nondecreasing at integer steps up to $a$, so the difference in question is at least
\[
 f(2t)-2E+f(s)+C\ \ge\ 2\delta_{\min}-2t+L\ge 2 .
\]
If any $\delta_i>N$, the single-negative bound for that donor plus the crosses of every other group already gives zero cokernel by (3). Thus assume all $\delta_i\le N$.

For general pairs **every** nonzero element of $W$ has matrix rank at least $m+1$. The projectivized variety of matrices of rank at most $m$ has dimension $m(a+b-m)-1$, and each generic pair tests one scalar. Equivalently, for a fixed nonzero matrix the scalar vanishing cuts out one hypersurface on each independent pair, so the universal incidence misses general tuples under hypothesis 1. In the following incidence estimates restrict to the constructible locus where the span of $F,G_i$ has this minimum-rank property. This is legitimate even before the last $N$ pairs are charged, since the omitted locus cannot project dominantly onto all the pairs.

For a linear space of $q\le m+1$ bilinear forms with minimum rank at least $q$, their common vanishing on a pair $(x,y)$ costs at least $q$ in codimension. Indeed stratify by the dimension $e$ of their evaluation on $x$. For $e=q$ the $y$ equations suffice. Otherwise the projective space of forms killing $x$ has dimension $q-e-1$. The incidence of such a form and $x$ has dimension at most $(q-1)+a-q=a-1$, by the minimum rank. Thus the $x$ stratum has dimension at most $a-q+e$, and the $y$ conditions cost $e$ more, proving the claim.

If $F,G_1,\ldots,G_m$ are independent, every outside pair therefore costs $m+1$. Projectivizing by common scale gives relative dimension at most
\[
 (N+\kappa_s-C)+\sum_i(N-\delta_i)-1-(m+1)N
 =\kappa_s-C-\sum_i\delta_i-1. \tag{4}
\]

It remains to exclude all proper-span strata. Choose $F$ and $h$ of the $G_i$ as a basis, $1\le h<m$. Choose one further $G_j$ and express it in that basis for at most $h+1$ scalar parameters. Since $G_j$ is not proportional to $F$, some basis $G_i$ has a nonzero coefficient. Discard all conditions from other nonbasis lifts except their rectangle and radial conditions. This counts a projection of the incidence; no parameters for those omitted lifts are needed. Fix $F$ and the other $h-1$ basis lifts. The equations of $G_j$ on $T_j$ now prescribe the $T_j$ rows and columns of $G_i$, in addition to its already prescribed $T_i$ rows and columns. Put $v=t_i+t_j$. The affine freedom for $G_i$ is at most $[N+E-f(v)]_+$ for $v\le a$, or zero for $v>a$. Indeed the homogeneous difference kills both spans of the union and is cut by the other $r-N-v$ fixed radial pairs; quotient independence holds on the generic fixed-pair space. By (3) this freedom is at most $N-(\kappa_s-C+2)$ in either case.

We can now charge codimension $h+1$ on each exterior pair using the independent basis. The relative projective dimension bound is
\[
 (N+\kappa_s-C)+(h+1)+(h-1)(N-1)
 +N-(\kappa_s-C+2)-1-(h+1)N=-1.
\]
Such a stratum therefore does not occur over generic data. There are finitely many choices of the basis and the extra index. In (4) the unique lifts make the projectivized fiber precisely the surviving covector space after projectivization. The upper bound on its dimension together with the source dimension lower bound yields the formula.

## Scope

For a single negative group there is no $m$-dependent minimum-rank requirement; see the single-negative proof. In the adjacent B2 case $f(s)<E<f(s+1)$ one has $s+1\le\lceil a/2\rceil$ by that proof. If every source in an oriented one-outgoing-edge diagram spends its allocated relations on a single receiver, the simultaneous single-receiver conclusions glue by the same open-intersection and perturbation proof, provided every residual receiver is filled. This does not prove that such a diagram always exists.
