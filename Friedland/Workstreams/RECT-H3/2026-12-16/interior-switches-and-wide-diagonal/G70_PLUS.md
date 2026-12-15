# G70 strengthening: a twentieth of the middle width, uniformly in the first axis

**M.** In the strict range let $a\ge5,\ L=a+b-2,\ t=c-L,\ R=\lceil abc/(L+c)\rceil$. Then the genuine critical tangent spaces span dimension $abc$, with the bounded integer-grid conclusion, whenever
$$
 b\ge256a(a+128),\qquad 1\le t\le b/20. \tag{1}
$$
More generally the proof for $t>256$ uses only $m\ge85000$ and $a/m\le .00006$ in place of the first width bound, with $m=\lfloor R/a\rfloor$. The improvement over G70 is that the proportional gap bound has no inverse power of $a$; the numerical threshold is also reduced. We use exact arithmetic throughout (including the terminating decimals).

**Inputs.** At c069511981b6d07b9545068d843f1fb0402af816, in Friedland/Workstreams/RECT-H3/2026-12-16, use all-large-first-axes/SECTOR.md §§1–3, exact-contact-flags-and-additive-band/NEAR_DIAGONAL.md, and for $a=5$ only the small offset paths of fixed-first-axis-unit-transport-near-diagonal/PROOF.md with offset-patterns.json. We also use the genuine cubic-root local theorem (original $q=1$ test, including its sector application); alternatively the smaller-gap calculation below that uses $3\ell$ needs no such theorem.

For $t\le256$, condition (1) gives $2b>(at-1)(2a-4+t)$, so use the four-consecutive-owners theorem. Henceforth $t>256$.

## 1. Margins and packet sizes

Write $h=R-am,\ D=2m-b,\ y=t-2D,\ z=D/m,\ \sigma=RL-c(ab-R)$. Place the owners on the cycle of length $a$, full edge $i\to i+1$. Write $M_i=m+u_i$, $K_i=b-M_i$, with $\sum u_i=h$. Set $s_i=u_i+u_{i+1}$, $d_i=D+s_i$, $\ell_g=c-M_g-M_{g-1}=a-2+t-D-s_{g-1}$. Our offsets satisfy $-1\le u_i\le2,\ -1\le s_i\le3$. The genuine sector theorem needs ordinary plus derivative count at each target; define
$$
 S_i=d_i M_i,\qquad x_g=K_g\ell_g-(R-M_g-M_{g-1}).
$$
The exact identity $\sum_i S_i=\sum_g x_g+\sigma$ follows by expansion. Distribute $\sigma$ integrally among the $x_g$ as evenly as possible, obtaining $X_g$. We will find integer label allocations $p_{ig}$ with row sums $M_i$, weighted column sums $\sum_i d_i p_{ig}=X_g$, and no use of $g=i,i+1$.

The following bounds use $m\ge85000,\ a/m\le.00006$ (implied by (1) as $D>0$). From
$$
 \frac{bt}{2L+t}-2<D<\frac{bt}{2L+t}+\frac2a
$$
we have $D\le t/2$ by integrality and $a\ge5$, $m=(b+D)/2$, $0<z\le.05$, and $D>t/2.051-2$, so $D\ge123$. For the auxiliary-only width variant, $D>0$ already follows from $a\le b,\ t\le b/20,\ t>256$; then $m/b\le .5125$, giving the same bounds. In particular
$$
 \ell_g/m\le1.06z+.00015,\qquad y\ge0.
$$
Indeed $t<2.051(D+2)$, $\ell_g\le a+t-D$, and $a/m\le.00006$. When $z>.01$ we have
$$
 y>t^2/(2L+t)-4/a>.0004m/4.101-.8>7
$$
using $t\ge2D$ and $2L+t\le4.101m$.

Here are useful uniform margin estimates:
$$
 |X_g-S_i|\le6.25m\quad\text{for every }g,i,\qquad
 (D-3.11)m\le X_g\le(D+5.16)m. \tag{2}
$$
Indeed with $\mu=R/a,\ \kappa=b-\mu,\ \delta=2\mu-b,\ \tau=c-2\mu,\ \Delta_j=M_j-\mu$,
$$
 X_g=\mu\delta-\Delta_g\tau-(\kappa-1-\Delta_g)(\Delta_g+\Delta_{g-1})+e_g,
 \qquad |e_g|\le1
$$
by the sector identity and even distribution. Here $0\le\mu\delta-Dm\le2m+D+2$, $0<\tau/m\le1.06z+.00015$, $|\Delta_g|\le2$, $|\Delta_g+\Delta_{g-1}|\le3$, and $0\le\kappa-1-\Delta_g\le m$. Also $(D-1.051)m\le S_i\le(D+3.101)m$ by direct expansion. This proves (2).

### Required cluster sizes

We arrange $\ell_g-d_i\ge2$ at every allowed edge. Also $M_i\ge K_g,\ 1\le d_i\le K_g-2$, since $D\ge123$ and $D\le .05m$. If $z\le.01$, it suffices that every positive $p_{ig}>.05m$, since $3\ell_g<.033m$. If $z>.01$, then $\ell_g-d_i=a-2+y-s_{g-1}-s_i\ge5$ by $y\ge8$. In this case $p_{ig}\ge\ell_g$ suffices by the cubic-root theorem: $p-\lceil p(d_i+1)/\ell_g\rceil=\lfloor p(\ell_g-d_i-1)/\ell_g\rfloor\ge4$. Thus every arithmetic lower bound below is tied to genuine isolated normalized clusters and the simultaneous private-middle-column argument of SECTOR.md, not to independent ideal transfer directions.

## 2. Offsets for $a\ge6$

Partition the original cycle into consecutive blocks of lengths 3 and 4 (possible for every $a\ge6$); let $N$ be their number. The block order used for traffic later may be different. Each block starts with $(0,u,1)$ in the offset word and has a fourth position $v$ if needed.

* For $h\le N$, give each block total 0 or 1, using $u=-1,0$ respectively and $v=0$ when present.
* For $N<h\le a-N$, choose totals from 1 through block size minus one, with $u=0,1$ and $v=0,1$.
* Otherwise choose totals equal to block size minus one or block size, using $u=1,2$ respectively and $v=1$ when present.

The totals have the desired possible sums, and the first two donors of each block have consecutive packet sizes $D+u,D+u+1$. They are interior donors: their forbidden targets are entirely in their own block. In the three cases $s_{\max}\le1,2,3$, respectively. The identity $R=\lceil a(2b+t)/4-at(2a-4+t)/(4(2L+t))\rceil$ gives $y>4(h-1)/a$. Thus $\ell_g-d_i\ge2$ at allowed edges: in the middle case for $a=6,7$ use $y\ge2$, and in the high case use $y\ge3$ since $N\le a/3$. The only remaining check is $a=6,h=5$: exactly one adjacent sum equals 3 and the others are at most 2. Its self-pair is forbidden ($g=i+1$), as required.

## 3. Order the blocks to control all boundary flows

For each block $B$ let $\rho_B=\sum_{i\in B}(S_i-X_i)$. These integers sum to zero and have absolute values at most $25m$. Order the blocks cyclically so every partial sum beginning at a selected origin has absolute value at most $25m$: at each step choose an unused nonpositive term when the running sum is positive, a nonnegative term when it is negative, and either when zero. The unused sum guarantees availability.

For the outgoing boundary after each block set $F$ equal to the nearest integer to $2.45Dm$, plus the current partial sum. Then
$$
 F_{\rm out}-F_{\rm in}=\rho_B,\qquad
 (2.45-25/D-1/m)Dm\le F\le(2.45+25/D+1/m)Dm.
$$
Each donor sends some labels across this boundary and the rest to one internal receiver. For a block of size $u\in\{3,4\}$ the real preliminary outgoing counts are $q_i^*=F/(u d_i)$. Round all but its first two to nearest integers. If the consecutive packet sizes of the first two are $r,r+1$, write $W$ for the residual weight. Choose the count on $r+1$ nearest its real value among integers congruent to $W\bmod r$, then determine the count on $r$ by exact subtraction and division. This gives integral $q_i$ with
$$
 \sum_{i\in B}d_i q_i=F,\qquad |q_i-q_i^*|\le D/2+4.
$$
The $r+1$ error is at most $r/2$ and the $r$ error is at most $(r+1)/2+(u-2)(D+3)/(2r)$. All others have error at most $1/2$. In particular $.52m<q_i<.92m$ by $D\ge123,\ z\le.05$.

Send $M_i-q_i$ labels internally to the position two steps ahead modulo this block; this is a permitted permutation even for size 3. All internal counts exceed $.079m$. The residual weighted demands at that block's targets are
$$
 Y_g=X_g-S_i+d_iq_i
$$
where $i$ is its internal predecessor. They sum exactly to $F_{\rm in}$. Writing $s$ for this receiving block's size and $F=F_{\rm in}$, (2) gives
$$
 Y_g\ge F/s-12.5m-(D+3)(D/2+4). \tag{3}
$$
Indeed $|F_{\rm out}-F_{\rm in}|/s\le6.25m$ from the individual bounds in the block.

## 4. Integral traffic across each boundary

For this single boundary let $u$ be the previous block size and $s$ the current one. Among the $u$ donors of the previous block, only its final donor can have a forbidden edge across, and at most one: the successor in the original owner cycle. Allocate every donor except the first two as evenly as possible to its permitted targets, preserving its outgoing count. All these positive entries are greater than $.129m$. The remaining column weights $W_g$ for the first two donors satisfy
$$
 W_g\ge
 F\left(\frac2{us}-\frac1{us(s-1)}\right)
       -12.5m-(D+3)(D/2+4)-3(D+3).
$$
Indeed (3) applies and each nonpaired donor has weight at most $F/u+(D+3)/2$. The possible missing edge adds at most $F/[us(s-1)]$ over uniform assignment; rounding the at most two donors' counts and their individual destination counts costs at most $3(D+3)$. The coefficient of $F$ is at least $5/48$.

Let $q_i,q_j$ be the prescribed outgoing counts of the first two, sizes $r,r+1$. Write $W=\sum_g W_g=r q_i+(r+1)q_j$. The real counts to a target $g$ are $q_i W_g/W,\ q_j W_g/W$. For the second donor take at each target the largest integer at most its real count congruent to $W_g\bmod r$. Its row shortfall is a nonnegative multiple of $r$ less than $sr$; add $r$ to that many positions in units of $r$, at most once per position. Determine the other counts by the weighted equations. The exact totals hold and the errors are at most $r$ and $r+1$ respectively. The following explicit estimates verify positivity and the genuine cluster sizes, including errors.

For an upper bound $Z$ on $z$ and $w$ on $1/D$, put $e=1/85000$,
$$
 C=2.45-25w-e,\qquad B=(1+3w)(Z/2+4e),\qquad
 T=5C/48-12.5w-B-3e(1+3w).
$$
Then $F/(Dm)\ge C,\ W_g/(Dm)\ge T$. Each paired row has weighted count in $[F/u-BDm,F/u+BDm]$, so its fraction of $W$ is at least $1/2-2B/C$. This follows by minimizing its share against the largest possible companion, using $u\le4$. Dividing by its packet size and allowing the integral error proves a lower bound for every paired entry divided by $m$:
$$
              T(1/2-2B/C)/(1+3w)-Z-3e .
$$
The elementary rational substitutions are as follows.

| Actual $z$ | $Z$ | $w$ | lower bound strictly above |
|---|---:|---:|---:|
| $z\le .01$ | .01 | $1/123$ | .051 |
| $.01<z\le .03$ | .03 | $1/850$ | .077 |
| $.03<z\le .05$ | .05 | $1/2550$ | .057 |

The last two bounds on $1/D$ follow from $D=zm$ and $m\ge85000$. These estimates give more than $3\ell_g$ in the first row and more than $\ell_g$ in the other two by §1. The desired arithmetic and actual rank therefore hold for every $a\ge6$.

## 5. Five owners

When $a=5$, $h=0$ uses the archived uniform-owner theorem G49B. Otherwise use the four explicit paths of G70 for $a=5$, except its $h=2,y=1$ and $h=3,y=2$ cases already covered by the four-consecutive-owners rounding criterion ($b\ge3t+8$). To specify the check completely, the offset words and correction paths in zero-based notation are:

| $h$ | word | path |
|---|---|---|
|1| $(0,0,1,-1,1)$ | $0,4,3,2,1$ |
|2| $(0,0,0,1,1)$ | $4,0,1,2,3$ |
|3| $(0,0,1,1,1)$ | $0,4,3,2,1$ |
|4| $(0,1,1,0,2)$ | $2,3,4,0,1$ |

Here $y\ge1,2,3,3$ respectively. Direct adjacent sums give $\ell_g-d_i\ge2$ on all permitted edges and $0\le s_i\le2$. At each path edge its two common permitted donors differ in packet size by one.

First assign a real baseline of $.28m$ labels on every permitted edge. This leaves weighted supplies at most $.17 Dm$ and nonnegative, and residual demands at least $.12 Dm$ by (2) and $D\ge123$. The bipartite permitted graph has at least three neighbors for a singleton donor and at least four for a pair, while any three donors see all targets. The residual weighted Hall inequalities therefore hold. Divide a feasible weighted flow by the corresponding packet sizes and restore the baseline.

Round the real label matrix to floors or ceilings with exact row sums and each **unweighted** column sum rounded to its floor or ceiling. This is the integral bipartite-flow theorem with these lower and upper capacities on entries and on the column-to-terminal edges; the real matrix is feasible. Each weighted column error now has absolute value at most $D+6$, because the common $D$ part sees error at most one and at most three entries contribute errors of weight $s_i\le2$. Errors sum to zero. Along the displayed path send the sum of errors on each cut by opposite label exchanges of the two common donors, giving unit shifts as in G70. Each cut costs at most $2(D+6)$ exchanges (use its smaller side), and each entry participates in at most two cuts. Hence the final counts, even allowing all intermediate moves, are at least
$$
                  .28m-1-4(D+6)>.079m.
$$
This satisfies the same genuine cluster tests of §1. Restoring the integer-grid bridge of the pinned sector proof completes (1).
