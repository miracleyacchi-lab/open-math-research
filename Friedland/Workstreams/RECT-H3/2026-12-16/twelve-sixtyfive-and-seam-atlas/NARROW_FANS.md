# Additional core fans below width 600

**M+C.** In strict rectangular H3, for $12\le a\le24,\ 274\le b<600,\ c\ge2L-5$ the critical tangent rank is $abc$ and a bounded integer witness exists. Thus with CORE_FANS the upper-flank cutoff on these axes is $274$. This note alone does not cover lower widths or $c<2L-5$.

Use CORE_FANS §1 in this packet, its frozen dependencies (e4a9da0519249347ba7059daf27d2121e06b2634), in particular HIGHER §§1–3, WIDTHFREE_SECOND §§2–3, and THIRD §§1–3. Variables have their meanings there. The arbitrary-width core lemma and its ordered-cell tests do not require $k=h+2$. For $k=h+1$ the same matrix has $kn-H_s$ rows in the relation basis and the same equations. The joint generality implies the first $h$ image planes span whenever $k\ge h$.

## 1. Additional core lemma

For each row below let $B$ be the number of core columns, $H$ the core quotient dimension, and $\theta=H/B-(h-1)$. Whenever $\theta$ is between the extreme fractions, the first $k$ core planes are jointly general up to quotient coordinates, using $p$ base rows and an actual product basis of the kernel.

|$k$|$h$|$p$|fractions|
|---:|---:|---:|:---|
|7|5|11|$0,1/3,1/2,1$|
|8|6|13|$1/3,1/2,2/3,1$|
|9|7|15|$1/2,3/5,2/3,1$|
|9|7|16|$1/4,1/3,1/2$|
|10|8|17|$2/3,3/4,1$|
|10|8|18|$2/5,1/2,2/3$|
|10|9|16|$0,1/2$|

The ordered-pair checks and determinant-one subdivisions are exactly those proved sufficient in CORE_FANS §1. The replay supplies 78 new fixed matrices, maximum 481 columns, all full rank mod 1009 at seed 1, including all required diagonal groups. The same exact arithmetic and characteristic-zero argument applies. These are auxiliary differential checks, not rank samples of large tensor formats.

## 2. Exhaustive scalar application

It remains to justify why these cores suffice in the asserted range. Take $E>3b$ by THIRD. For each $a,b$ the replay enumerates $3b<E\le\lfloor abL/(3L-5)\rfloor$ and the full nonempty intervals
$$
 \max(2L-5,\lfloor(r-1)L/(E+1)\rfloor+1)
 \le c\le
 \min((a-1)(b-1)-1,\lfloor rL/E\rfloor)
$$
with $r=ab-E$. The code looks for $4\le k\le10$ passing the two refined inequalities of HIGHER §2 at the smallest $c$, as recorded in THIRD §3. These require $f=E-L\ge L,\ E\le(k+1)(b-1)$ and, for $D=c-L$,
$$
 ((k-1)L-E)D\ge L^2,\quad
 k(b-2k+2)Lf\ge(b-k+1)E^2,\quad
 fDL-L^3\ge(a+k-3)(f^2-L^2).
$$
They imply the required small- and large-contact contradictions throughout the interval. The second inequality also handles the $1/u$ term for small contacts.

For full record dominance choose a reserve $0\le t\le a+k-2$, $B=b-k,\ H=E-t,\ h=\lceil H/B\rceil\ge2,\ T=\lfloor B/h\rfloor\ge k$ and
$$
 p=a-\lceil((a-1)k-t)/T\rceil,\quad k\le p<a,\quad (p-1)k\ge t,\quad p+k-1\ge t .
$$
Then $(a-p)T\ge(a-1)k-t$. If $h+(h-1)(k-h)_+\le p$, HIGHER §3 applies directly. Otherwise require one of the present or CORE_FANS tables with this $k,h$, within its stated interval for $\theta$, using at most $p$ base rows. Surplus base rows are zero with their coordinate product kernels. This substitution in the scalar lift is valid verbatim as in THIRD §2: after normalizing the scalar reserve, the product core gives the general private row planes in the $H$-dimensional quotient; the first $h$ span. WIDTHFREE_SECOND §3.1 supplies the scalar product basis and HIGHER §3 lifts each unmarked member by $h$ independent private slots. This proves genuine dominance also at nonzero $t$, without changing any crossed cell.

For the twelve intervals needing a different scalar test, the code checks the same full-record gate at one fewer mark and applies THIRD §3 (1)–(3) at the largest $c$. The least $g$ is computed by the two stated necessary lower bounds, using (2) only in its permitted case. Every remaining $w,g$ fails (3). Hence full rank holds at that endpoint and by projection throughout its constant-rank interval.

**C.** Run `node narrow_fans.mjs > out; cmp out narrow_fans.log`. The first 78 lines have the format of core_fans.log; the last gives method counts. There are 4,616,344 nonempty intervals and 5,787,439 triples with $E>3b$: 4,426,732 intervals pass by HIGHER, 189,600 by the core tables and 12 by the integer test. Integer comparisons are exact: in this box $L<622,\ E<5000,\ c<5000,\ r<14400$ and all intermediate integer cross-products in the comparisons are below $10^{13}$. The floor and ceiling operands use small integers (numerators below $10^9$ and denominators below $10^4$); thus binary64 rounding cannot cross an integer. No interval requires a full tensor-rank calculation.

The resulting full critical tangent minor gives the bounded witness by integer grid interpolation as in CORE_FANS.

CORE_FANS means the frozen proof at `5c58829710602c07debca018ee104c7769434c83`, nine-ten-and-core-fans/CORE_FANS.md. No private source is needed for replay.
