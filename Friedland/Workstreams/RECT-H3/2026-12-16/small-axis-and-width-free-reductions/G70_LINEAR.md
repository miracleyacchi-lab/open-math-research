# Linear-width addendum: $b\ge40000a$ suffices through $t\le b/20$

Under the strict H3 hypotheses $a\ge5$ and $1\le t=c-L\le b/20$, the width gate in the block-transport theorem can be replaced by
$$                            b\ge40000a. $$
The proof for $t>256$ already applies as $m\ge85000,\ a/m\le .00006$ in this range. For $a\ge10000$ one can also use the independently pinned all-first-axes theorem in 2026-12-16/inclusive-boundary-and-narrower-box at c4d230998d81df0fa3472ba8ca5e3970793d72d1; this last input is used here only to dispense with $t=1,\ a\ge10000$. If $a<10000$ then $t=1$ satisfies the four-owner criterion $2b>(a-1)(2a-3)$. Thus assume $2\le t\le256$.

Use $m,h,D,y,S_i,X_g,s_i$ as in the block-transport proof. We may suppose the four-owner rounding fails since $b\ge3t+8$; if $h=0$ use G49B. Necessarily
$$ t(2a-4+t)>80000,\qquad a\ge31. $$
Indeed the difference between $a(2b+t)/4$ and the unrounded critical value is $at(2a-4+t)/(4(2L+t))$ and must be at least $1/4$. Also $m\ge19999a$ since $R/a>b/2$.

## 1. Moderate owner counts, $31\le a<265$

The last strict inequality in $t$ forces $t\ge124$, hence $60\le D\le128$ by the sharper $D>bt/(2L+t)-2$ and $2L+t\le2.0003b$ in this range. Use the offset blocks of lengths 3 and 4 from the main proof. Its margin estimates (2) hold, as $m\ge85000,\ a/m\le .00006$, $D>t/2.051-2$, and $z\le.05$; no use of $D\ge123$ is needed for those margin estimates. The allowed graph omits only each donor's own and successor targets. Assign baseline $m/[2(a-2)]$ labels on each allowed edge. The remaining weighted supplies are positive and at most $.54 Dm$, and demands are at least $.42 Dm$ by (2). A singleton sees $a-2$ targets and a pair at least $a-1$; any three see all. Hence the remaining weighted Hall inequalities hold, giving a real allocation with this baseline.

Round **separately within each packet size**. Keep the integer row totals exactly, floor/ceil each entry, and also floor/ceil every column-prefix total within that size (the sum from the first through any specified target, in the same fixed order for all sizes). This follows by integral flow: each donor node sends to its target nodes, then send the cumulative flow along the path of targets with the stated integer bounds on each path edge; the original real flow is feasible. With at most five sizes the total weighted error on every prefix is at most $5(D+3)$. Correct it by the unit exchanges along the target path in this order. For any pair of consecutive targets a block disjoint from both exists since there are at least three blocks. Its first two donors can serve both and have consecutive packet sizes. Each entry is affected by at most two path edges. Thus all final positive counts are at least
$$
 m/[2(a-2)]-1-10(D+3)>8600>3(a+256)\ge3\ell_g .
$$
This uses actual cluster sizes and the main proof's $\ell_g-d_i\ge2$.

## 2. Large owner counts and bounded gaps, $a\ge265$

We give the detailed changes to the archived SECTOR small-gap argument in 2026-12-16/all-large-first-axes. No assumption $a\ge200000$ is needed here. We have
$$
 h=\left\lceil ay/4-at(2a-4+t)/(4(2L+t))\right\rceil,\qquad
                  y/4-.0025<h/a\le y/4,\quad 1\le y\le4.
$$
Indeed the rounding failure implies $h\le ay/4$ and the subtracted term divided by $a$ is below $.0025$.

Use these cyclic $u_i$ words of sum $h$:
* $y=1$: a binary word with isolated ones.
* $y=2$, $D\ge1$: a binary word with $\lfloor a/4\rfloor$ nonempty runs of ones and the same number of nonempty runs of zeros.
* $y=2$, $D=0$: a binary word with isolated ones.
* $y=3$: a binary word with isolated zeros.
* $y=4$, $D\ge0$: repeat $(0,2,1,1)$ exactly $\lfloor .24a\rfloor$ times. Use ones on the remaining positions except for $a-h$ isolated zeros away from the ends; this fits since $a-h<.0025a$ and at least $.04a$ positions remain.
* $y=4$, $D=-1$: a binary word with isolated zeros; then $t=2$.

By counting adjacent sums, the positive sizes $d_i=D+s_i$ form one, two or three consecutive integers, each occurring at least $.23a$ times. If there is only one positive size it is 1. The smallest positive size is $d_-$ and all $D+y-s_{g-1}$ lie between $d_-$ and $d_-+2$: for the isolated cases this follows directly from the two adjacent sums, and for the three-size cases the values reflect the interval. For every target
$$
 x_g=m(D+y-s_{g-1})-(D+u_g)(D+y+a-2-s_{g-1})-h+s_{g-1}.
$$
The correction after the first term has absolute value at most $130(a+130)+a+3\le195a$. Distributing the slack evenly changes each count by at most $(2L+t)/a+1\le (4m+2a+254)/a+1$ (if $D=-1$, use $b=2m+1$). Consequently $X_g/m$ differs from $D+y-s_{g-1}$ by less than $.026$. The ratio of the smallest to largest demand is greater than $.32$.

For a positive size $d$ let $N_d$ be its total label count. With $T=\sum_g X_g=\sum_d dN_d$, the ideal counts $N_d X_g/T$ are between $.073m$ and $3.13m$ since $.23a(m-1)\le N_d\le a(m+2)$. Round all but the two smallest class rows to floors/ceilings preserving row sums. On the second smallest row choose the largest integers below or equal to ideal congruent to the remaining weighted demands modulo $d_-$; then add $d_-$ to distinct positions to restore its row sum. Determine the smallest row by weighted subtraction and division. As in the main proof this is possible since the row shortfall is a nonnegative multiple of $d_-$ less than $ad_-$. Entry errors are at most $d_-+1+(d_-+2)/d_-<140$. A single class of size 1 needs no correction. We thus have integer counts
$$
                     .07m\le q_{dg}\le3.2m.
$$

### Real owners by short-radius intervals

For a fixed class with $n\ge .23a$ donors, take circular target intervals of lengths $q_{dg}$ as in SECTOR §6. Initially the donor starts are equally spaced at distance $N_d/n$. A donor may use a provisional start $x$ if the arc from $x-m/8$ to $x+9m/8$ meets neither forbidden target. Each donor excludes at most ten positions (two arcs of length at most $4.45m$, spacing at least $m-1$). Each position excludes at most 40 donors, since its arc of length $1.25m$ meets at most $1.25/.07+2$ intervals and each target excludes at most two donors. Here $n>50$; Hall follows as any nonempty set of at most $n-10$ donors sees at least $n-10$ positions and any larger set sees all. Place the genuine donor intervals in this order. Starts move at most $3n<m/128$ and lengths are at most $m+2$.

Use every edge whose two intervals are within $m/16$; all are permitted. Each donor has degree at most 19 from the lower bound on target lengths. Give each such edge the lower bound $\lfloor m/2048\rfloor$. As in SECTOR §6, for a union $U$ of donor intervals its original Hall slack $S$ is at least $|U_{m/16}|-|U|$, with subscripts denoting neighborhoods. Any outside donor having an edge into a target seen by $U$ lies wholly in $U_{4.5m}$ (two edge distances, the target length and that donor's length). Thus there are at most $72S/(m-1)\le73 S/m$ such donors by the elementary gap formula. The slack lost to all lower bounds is at most $(73S/m)19m/2048\le S$. The residual margins are nonnegative, since each target meets at most six donors including the neighborhood, has demand at least $.07m$, and the donor bound is also immediate. Integral flow gives all required counts. Every positive edge has $\lfloor m/2048\rfloor\ge3(a+130)\ge3\ell_g$.

All $d_i$ are nonnegative, and $\ell_g\ge d_i+2$ by $a\ge265$. In the only case where not all $M_i\ge K_g$, namely $D=-1$, the positive donors are the high-to-high edges; the active-only path and unrestricted ordinary columns of the archived small-gap argument apply exactly. Hence the genuine packet and grid conclusions follow.
