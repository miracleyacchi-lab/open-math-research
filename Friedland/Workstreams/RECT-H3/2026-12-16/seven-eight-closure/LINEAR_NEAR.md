# First third of the long-axis gap at linear width

**M.** In strict H3 write $L=a+b-2,\ t=c-L,\ R=\lceil abc/(L+c)\rceil,\ E=ab-R$. Then the actual tangent sum spans dimension $abc$ and the official grid witness exists for
$$ 1\le t\le b/3,\qquad
    (a\ge100,\ b\ge100a)\quad\text{or}\quad(25\le a<100,\ b\ge400a). \tag{1} $$
There is no finite rank premise. The new points are a different three-size word, two transportation tests, and controlled collisions at the small end of the linear-width range.

**Inputs.** Under Friedland/Workstreams/RECT-H3/2026-12-16 at 72f08c7bb48c600aeeb26a8b768d110bcc00f6b8 use five-rows-and-third-width/{WIDE,TINY}.md, interior-switches-and-wide-diagonal/CUBEROOT.md, all-large-first-axes/{SECTOR,SECOND_AND_SMALL_GAPS,FIRST_GAP}.md, boundary-repair-and-million-first-axis/PROOF.md §1 (G73), and exact-contact-flags-and-additive-band/NEAR_DIAGONAL.md (four owners). Also use the archived G49B and canonical positive and equality results as in those papers. The estimates below replace the old numerical ranges; they do not apply those conclusions outside their gates.

Use cyclic owners with $R=am+h,\ 0\le h<a,\ D=2m-b$, owner counts $M_i=m+u_i$, $\sum u_i=h$, $K_i=b-M_i,\ s_i=u_i+u_{i+1},\ d_i=D+s_i$. The full receiver of $i$ is $i+1$ and $\ell_g=c-M_g-M_{g-1}$. Let $N_g=R-M_g-M_{g-1}$ and $X_g=K_g\ell_g-N_g+\sigma_g$ with $\sigma_g$ summing to $\sigma=RL-cE$ and within one of its mean. Then $\sum X_g=\sum M_i d_i$ by direct expansion.

## 1. The range $30\le t\le b/3$

Apply the construction in WIDE with its balanced binary word, centered allocation, no-mixed convention, opposite supplements, private-coordinate rank and independent representatives. We verify all margins. Put $r=t/b$. We have $a\ge25,\ b\ge10000,\ m\ge b/2\ge50a$ in this range. Indeed
$$
 bt/(2L+t)-2<D<bt/(2L+t)+2/a,\qquad
 D\ge13,\quad 2D\le t,\quad D/m\le .251 .
$$
Use $30/(2.02+.003)-2>12$, integrality, and $D<b/7+.08$. The range of cyclic partial sums in WIDE is at most $2b+t+6a\le4.787m$. Hence both regular sizes $p$ at every donor satisfy
$$
 |p-m/2|\le 2.645m/D+2,\qquad .295m\le p\le.705m .
$$
Here the centered range costs half its length and the choice of the median value of $s_i$ costs at most $m/4$ in the numerator as in WIDE §1, with at most one unit for centering and the final floor. For $D\ge25$, $p\ge.393m$. Also
$$
 a-4+t/2\le\ell_g\le rm+1.2a+1\le.358m,\quad \ell_g-d_i-1\ge a-7 .
$$
The upper bound follows by substituting the lower estimate for $D$ in $\ell_g-rm=t-(1+r/2)D-rb/2+a-2-s_{g-1}$. If $D<25$ then $t<27(2.02+1/3)<64$, so $\ell_g\le a+64\le p$ as well. Consequently
$$
 \ell_g\le p\le K_g,\quad p-d_i\ge .14m,\quad
 3(D+2)\le m,\quad 2(D+2)\le K_g.
$$
For the supplement use $d_i/m\le.252$ if $D\ge25$ and $d_i\le26$ otherwise. Notice $\ell_g\ge36$ and $\ell_g-d_i-1\ge18$, so CUBEROOT and private pooling apply at the three lengths $\ell_g,\ell_g-1,\ell_g-2$.

The foreground of WIDE §3 fits since the unassigned ordinary count is at least $(a-2)m-2(m+1)$ and $\sigma_g\le(2L+t)/a+1\le.19m$. Its mixed part is at most $.505m$. For any $s\ge1$ background groups the freely projected supplement size is at least $.14ms$ and $.14ms\ell_g-.505m\ge.705ms$. Thus the same product-space rank increment covers the required lesser of remaining codimension and group sizes. This verifies every margin for the actual WIDE proof.

## 2. Integer sizes for $2\le t\le29$

Use the four-owner criterion whenever $R=\lceil a(2b+t)/4\rceil$ (we have $b\ge3t+8$) and G49B when $h=0$. Otherwise put
$$
 y=t-2D,\qquad 0<e=ay-4h=a(2b+t)-4R\le\frac{at(2a-4+t)}{2L+t}.
$$
In particular $t\le4$ is already covered for $25\le a<100,\ b\ge400a$, since the right side is then less than one. In all remaining cases
$$
 y/4-.083<h/a<y/4,\quad 1\le y\le4,\quad -1\le D\le14.
$$
Indeed $t(2a-4+t)/(4(2L+t))\le29(2+25/100)/800<.083$ when $a\ge100$, and the bound for smaller $a$ is even smaller (less than $.028$). We have $m\ge b/2-1/2\ge4999.5$.

Take these cyclic words, using $h$ ones in any binary case:
* $y=1$: isolate ones. Then $D\ge1$ and the two sizes are $D,D+1$.
* $y=2,D\ge1$: use $\lfloor.16a\rfloor$ nonempty runs of ones and equally many nonempty zero runs. This gives sizes $D,D+1,D+2$.
* $y=3$: isolate zeros. Then $D\ge0$ and the sizes are $D+1,D+2$.
* $y=4,D\ge0$: repeat $(0,2,1)$ exactly $\lfloor a/3\rfloor$ times, append ones in the remaining positions, and change exactly $a-h$ of the twos to ones. This gives sizes $D+1,D+2,D+3$.
* For $t=2$ the two further possibilities are $y=2,D=0$ (isolate ones), and $y=4,D=-1$ (isolate zeros). In these cases the positive size is 1 alone. The zero-size donors only supply their full edge and ordinary rows.

For each positive size $d$ its number $n_d$ of donors is at least $.24a$. Indeed isolated ones or zeros in the first and third cases give two frequencies each at least $.334a$. For $y=2,D\ge1$ the counts are $a-h-r_0,2r_0,h-r_0$ with $r_0=\lfloor.16a\rfloor$, giving the asserted lower bound even at $a=25$. For $y=4,D\ge0$, the counts before changing twos are $r_0,a-2r_0,r_0$ for $r_0=\lfloor a/3\rfloor$. Each change raises the first by one, leaves the middle unchanged and decreases the last by one. Now $r_0-(a-h)\ge.24a$, using $.083a$ and $a\ge100$ or $.028a$ and $a\ge25$. The single-positive cases have at least $.834a$ such donors. Let $d_-$ be the least positive size. In the multiple-size cases $D+y-s_{g-1}$ is in the same interval of positive sizes, and in the two single-size cases it is 1 or 2.

We have the exact identity
$$
 X_g=m(D+y-s_{g-1})-(D+u_g)\ell_g-h+s_{g-1}+\sigma_g,\qquad
 \ell_g=D+y+a-2-s_{g-1}\le a+16 .
$$
Since $\sigma_g\le(4m+2a+31)/a+1$, putting $B_g=D+y-s_{g-1}$ gives
$$
 B_g-.024(D+2)-.021\ \le X_g/m\le B_g+.20 .
$$
The left subtraction improves to $.009(D+2)+.006$ for the smaller-axis range using $m\ge200a$; the right side allows $D=-1$ as well. With $T=\sum X_g$ and $N_d$ now denoting the number of labels from donors of size $d$,
$$
 am(D+y/2-.166)\le T\le a(m+2)(D+y/2),\qquad
 n_dm\le N_d\le n_d(m+2)
$$
by summing the sizes.

For the multiple-size cases the ideals $N_dX_g/T$ are between
$$ .452(n_d/a)m\quad\text{and}\quad1.76(n_d/a)m . $$
For example if $y\le2$ the lower ratio before $m/(m+2)$ is at least $(D-.024(D+2)-.021)/(D+1)$ for $D\ge1$; if $y\ge3$ it is at least $(D+1-.024(D+2)-.021)/(D+2)$ for $D\ge0$. The upper ratios before $(m+2)/m$ are at most $2.20/1.334$ for $y=1,3$ and $3.20/1.834$ for $y=2,4$. In the smaller-axis case the lower coefficient improves to $.650$: use the smaller subtraction above and $D\ge2$ for $y\le2$, $D\ge1$ for $y\ge3$ since $t\ge5$.

As in TINY §2 round the largest row if three sizes occur, keeping its sum. On the second smallest use the congruence of each remaining weighted demand modulo $d_-$, rounding down to that congruence class and adding $d_-$ at distinct targets to restore the sum. The shortfall is a multiple of $d_-$ and less than $ad_-$, by the total identity. Division gives the smallest row. The largest possible entry error is bounded by $d_-+1+(d_-+2)/d_-\le20$. For a single positive size take $X_g$ itself. The resulting integer target counts $q_{dg}$ per size have exact margins and satisfy
$$
  .104m\le q_{dg}\le2.21m .
$$
For the lower bound in the rounded case use $.452\cdot.24-20/4999.5>.104$. For the single-size cases $X_g/m\ge1-.024(D+2)-.021$. In the smaller-axis regime we retain the sharper bounds
$$
 .650(n_d/a)m-20\le q_{dg}\le1.78(n_d/a)m
$$
since $20\le.02(n_d/a)m$.

## 3. Two transports for $2\le t\le29$

In each size class set $n=n_d,\ p=a+17$. Edges from owner $i$ to $i,i+1$ are forbidden. We need every positive group size at least $p$.

For $a\ge100$ use the consecutive target intervals in the original cyclic order, lengths $q_{dg}$ on the circle of length $N_d$. At the $n$ provisional starts of spacing $N_d/n\in[m,m+2]$ permit donor $i$ at $x$ only if
$$ [x-2a-p,\ x+2a+m+2+p] $$
misses both forbidden target intervals. The arc length is at most $1.13m$ using $m\ge50a-.5$. Each of the two forbidden intervals blocks at most four starts since $1.13+2.21<4$. Each enlarged arc meets at most $1.13/.104+2<13$ consecutive intervals; they exclude at most 13 donors (the run and its immediate predecessor). Since $n\ge24$ and $n-8>13$, Hall holds. Place consecutive donor intervals in matched order. Each start moves by at most $2n\le2a$. Every pair at interval distance at most $p$ is thus permitted. We have $4p\le.104m$, and no pair of intervals sums to the circumference. G73's integer boundary repair gives the stated minimum edge size, with no change of margins or forbidden edges.

For $25\le a<100,\ b\ge400a$ preassign $p$ labels on **all** allowed edges. Each interior row retains at least $m-ap>0$ labels. The residual column counts are positive since
$$ q_{dg}-np\ge(n/a)(.650m-ap)-20>0 $$
by $ap/m\le116/200$. In the residual bipartite transportation problem any three donors see all targets. A set of one or two misses at most two targets, and the residual total in its neighborhood is at least
$$
 n(m-ap)-2\cdot1.78(n/a)m
 \ \ge\ .24m\left(a-\frac{a(a+17)}{200}-3.56\right)>2(m+2),
$$
where the concave quadratic is checked at 25 and 99. Thus the weighted Hall criterion holds (or clone donors and targets by their individual residual counts). Integral allocation follows.

At each positive group with $P\ge p$ labels, $P\ge\ell_g$ and $\ell_g-d_i-1\ge3$ by the preceding ranges. Thus $P-\lceil P(d_i+1)/\ell_g\rceil\ge3$. The SECTOR §3 middle pooling proof applies by CUBEROOT on the actual selected group, as in TINY §3; in particular no $P\ge3\ell_g$ restriction is needed. The isolated groups and Hamilton path in SECTOR §§1–2 realize these tests jointly as nonempty rank opens. Sources with zero residual dimension need only their ordinary and full rows. In the $D=-1$ case only high-to-high edges send derivatives; every active path vertex then has $M_i=m+1\ge K_g$ and all other low owners have only ordinary tests. Apply the disjoint-path argument of SECOND_AND_SMALL_GAPS for this case. Thus no generic quotient surjectivity on a low owner of insufficient dimension is assumed.

## 4. The case $t=1$

Here we use FIRST_GAP's collision construction with improved integer transport. We check the arithmetic including its exceptional branch rather than invoke its large width bound.

As before assume $e>0$, otherwise use NEAR_DIAGONAL. By the canonical positive and equality results we may take $nL<E<f(n+1)$, $f(j)=j(L-j+1)$. Set $x=a-2n$. Then
$$
 xb>n(2a-3),\qquad (x-2)b<(n+1)(a+x-3-n/L),\qquad
 0<e\le a(2a-3)/(2b+2a-3)<x .
$$
These follow immediately from $E=\lfloor abL/(2L+1)\rfloor$ as in FIRST_GAP. In particular $x,e$ have the same parity. The smaller-axis case is already covered by $e<1$, so $a\ge100$. Since $n+1>ab/(2L+1)>.49a$, $x<.04a$ and $n(n+1)<L$ gives $b>.22a^2$. If $x\ge5$ the second inequality would give $b<.18a^2$. Hence $x=e+2$, $e=1$ or $2$, and
$$
 b< (a-e)(a+e-1)/(2e)<a^2/(2e).
$$
In particular $a>200$. The first inequality gives $b>(a-4)(2a-3)/8$, so $m=\lfloor b/2\rfloor\ge.120a^2$ (and this is $\lfloor R/a\rfloor$).

Use the geometry of FIRST_GAP: a four-class has four equal full slopes, costing exactly two full rows at each of its four evaluations. Its three within-class differences at each evaluation give twelve genuine derivatives on the assigned uncovered low target. Ordinary tests there supply the fourth middle member per evaluation. Collided labels are never normalized by the vanishing slope difference; all regular labels use the usual distinct full slopes and final separate clusters. The three rank tests there are: (i) at a sacrificed target, its raw demand plus eight per class from its predecessor must be nonpositive; (ii) at an uncovered target with demand $x_*$, use $q_*=\lceil x_*/12\rceil$ classes with $4q_*\le K_g$; (iii) at matched targets use enough ordinary and regular $d=1$ derivatives, with SECTOR as above. At (i) arbitrary exterior ordinary pairs fill the quotient by the actual remaining pivots. At (ii) independent middle class vectors and four independent third vectors within each class give the literal rectangles and the other ordinary pairs are free. At (iii) retain only regular assigned groups in the kernel specialization; collided labels give just their ordinary rows there. These are separate open tests on the same family, as proved in FIRST_GAP.

For even $b=2m$, $a=4h+e$. Separate the $h$ high owners by at least three lows each. The low-to-low targets have raw demand $m-h$; use $e$ uncovered among the second lows after highs (not the last lows before highs), the other $2h$ matched. The high-to-low and low-to-high targets have demands $1-h,3-a-h$ and are sacrificed. Spread $Q=e\lceil(m-h)/12\rceil$ classes within one over the $h$ low-to-high donors, with the required equal number for each uncovered target. There is no forbidden endpoint. We have $Q\le.0214a^2$ and $h\ge.247a$, so $8\lceil Q/h\rceil<.74a<a+h-3$, and $4q_*<m$. Thus the first two tests fit. Total regular supply minus matched demand is $2h^2+h-4Q>0$.

For odd $b=2m+1$ put $l=(a+e)/4$ lows, separated by at least two highs each. The high-to-high targets have demand $2-h$ and are sacrificed. Choose $e$ uncovered lows; the remaining $l-e$ lows (demand $m+l$) and the $l$ highs following lows (demand $m-h+1$) are matched. Spread $Q=e\lceil(m+l)/12\rceil$ classes within one over the $2l-e$ high-to-high donors. Now $Q\le.0214a^2$ by $em<a^2/4$ and $l\le.253a$, so $8\lceil Q/(2l-e)\rceil<.40a<h-2$ and $4q_*<m+1$. Total regular supply minus matched demand is $2l^2+l-e-4Q>0$.

In both cases let $N\ge.49a$ be the number of regular donors, equal to the number of matched targets. Spread the surplus within one over those targets. Their new counts are in $[m-a,m+3a]$ since each surplus is at most $a^2$. The regular donors' remaining counts lie in $[m-a,m+1]$. Use the circular matching argument of §3 with the matched target intervals in any order, the $N$ equally spaced starts of spacing at least $m-a$, and the enlarged arcs $[x-m-p,x+2m+1+p]$. The drift is bounded by $4Q+N<m$: on any prefix before removing four-classes the counts differ by at most one per donor, and the prefix discrepancy of the removed amount from its prorated share is at most $4Q$. Here $a/m\le1/(.120a)<.042$, so each arc has length less than $3.10m$, individual target lengths are at most $1.126m$, and each donor excludes at most ten starts (five per forbidden interval). Each arc meets at most $3.10/.958+2<6$ target intervals, excluding at most twelve donors. Thus Hall holds since $N\ge.49a>22$. G73 applies with $4p\le m-a$ and yields the matched counts in groups of size at least $p$. As in §3 CUBEROOT and the genuine pooling test suffice on these groups; all incidence and membership statements are exactly those just checked for the three collision tests.

Together §§1–4 cover (1). In every case actual open rank witnesses at each receiver give simultaneous rank; reversing the ordered perturbations yields the true full tangent rank, and interpolation of its nonzero integer minor on the standard grid gives the official witness. No claim for smaller widths is made here.
