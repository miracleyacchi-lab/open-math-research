# Eleven rows: an eight-row core, the long flank and exact end checks

**M+C.** For $a=11$ and every $11\le b<c<10(b-1)$ the general critical rank-one tangent sum spans dimension $11bc$, and the bounded integer-grid conclusion holds. Put $L=b+9,\ R=\lceil11bc/(L+c)\rceil,\ E=11b-R$. This is a proof with two different finite components: fixed auxiliary tests proving a uniform geometric result, and a bounded enumeration at the explicitly delimited remaining widths.

Frozen references under Friedland/Workstreams/RECT-H3/2026-12-16 at e4a9da0519249347ba7059daf27d2121e06b2634: five-rows-and-third-width/{HIGHER,POLES}.md (including the SECOND reserve proof they use), first-gap-and-widthfree-third/{FIRST_GAP,THIRD,NINE_TEN,NINE_TWENTYFOUR}.md, six-row-closure/SIX_GATES.md (GATES), seven-eight-closure/BAND.md. Also use second-gap-and-donor-packing-limits/SECOND_GAP.md at 6ca201c9358e479bda99f089e3dc1501e9db60e8 and the upper seam proof for nine through twenty-four rows, with their inputs.

## 1. A width-free six-plane core in the fourth height

**Claim.** For every $B\ge1,\ 3B\le H\le4B$, a quotient of $X\otimes Y$ with $X=\mathbf C^8,\ Y=\mathbf C^B$, by $8B-H$ independent actual products, realizes six general $B$-planes as the images of rows $1,\dots,6$ in dimension $H$, allowing quotient basis changes.

For a quotient $F:X\otimes Y\to V$ write $F_i(y)=F(e_i\otimes y)$ and list its kernel basis products $x_j\otimes y_j$. Work where all six marked row maps are injective. The proof of the differential criterion POLES §1 applies with **two** unmarked rows: a cotangent annihilator has maps $T_i:V\to Y$ with $T_iF_i=0$ for $i\le6$. Varying the quotient basis gives $\sum_{i\le6}F_iT_i=0$, so
$$
 \sum_{i\le6}e_i\otimes T_i=\sum_j (x_j\otimes y_j)\beta_j,\qquad\beta_j\in V^* .
$$
Vary the products independently, using $\dot F(x_j\otimes y_j)=-F(\dot x_j\otimes y_j+x_j\otimes\dot y_j)$. This gives
$$
 \beta_j F(x_j\otimes Y)=\beta_j F(X\otimes y_j)=0
$$
and comparison of the eight rows gives
$$
 \sum_j x_{j i} y_j\otimes(\beta_j F_i)=0 \quad(1\le i\le6),\qquad
 \sum_j x_{j i} y_j\otimes\beta_j=0 \quad(7\le i\le8).
$$
A trivial solution space forces surjective differential and hence dominance. The differential allows unrestricted product variations, even at a block specialization.

Use the consecutive pairs of (width, quotient height)
$$
                  (1,3),\ (3,10),\ (2,7),\ (3,11),\ (1,4).
$$
The ratios increase and adjacent determinants equal one. Thus every $(B,H)$ in the asserted cone is a nonnegative integral combination of two adjacent pairs: choose a bracketing interval and invert its unimodular matrix. Take that many separate column blocks; in a block $(n,h)$ take $8n-h$ generic products supported there. Their quotients form a direct sum.

Here are the exact ordered-block tests used by core8.py. Fix a source $(n,h)$ with products $(x_j,y_j)$ and a target $(m,k)$ with products $(X_l,Y_l)$. For a diagonal test the blocks and lists are identical; otherwise even equal types use distinct lists. Represent the component of $\beta_j$ on the target by its pullback, an $8\times m$ covector matrix $Z_j$. The necessary linear equations are
$$
 X_l^{\mathsf T}Z_jY_l=0\ \text{for all }l,\qquad
 x_j^{\mathsf T}Z_j=0,\qquad Z_j y_j=0\ \text{only on the diagonal},
$$
and for each source coordinate $u$,
$$
 \sum_j x_{ji}y_{ju} Z_j[i,:]=0\quad (i\le6),\qquad
 \sum_j x_{ji}y_{ju}Z_j=0\quad (i>6).
$$
The first equation says the pullback factors through the target quotient; the other equations are exactly the preceding necessary conditions split by the source column and the target argument. In particular no diagonal singularity condition is imposed across different blocks.

For all ordered types of distance zero or one in this list there are 13 distinct-block tests and 5 diagonal tests. The log gives source width/height, target width/height, diagonal flag, seed, rank and column count. All 18 attain $8m(8n-h)$, at most 336 columns, over GF(1009). Each test also verifies that the radial list together with the full coordinate basis of *each individual* marked row has the expected rank, ensuring independence and row injectivity. The generator is $z\leftarrow48271z\bmod2147483647$ with seed 1 for sources and 2001 for distinct targets, using $z\bmod1009$ for coordinates. The nonzero minors lift to characteristic zero as these are literal integer coefficient matrices. Each test gives a nonempty open on the corresponding product lists. For any chosen finite number of blocks, all the tests are simultaneous nonempty opens on an irreducible product of list spaces, since one may pull back each test independently to that space. Thus all $\beta_j$ vanish at a common point. This proves the claim for arbitrary width, not by extrapolation of any list of H3 ranks.

## 2. Wide upper flank

Assume $b\ge70,\ c\ge2L-5,\ E>3b$. Put $Q=E/L,\ u=Q-1,\ U=L/(c-L)$. Then
$$
 3-27/L<Q\le\frac{11(L-9)}{3L-5}<11/3,\qquad
 8/5<u<8/3,\qquad U\le79/74 .
$$
Take $k=6$ actual marks, eight base rows, and scalar reserve $13$. With $B=b-6$,
$$
 3B<E-13\le4B.
$$
Indeed $E\le11bL/(3L-5)=11b/3+55b/[3(3L-5)]<11b/3+7$, giving the upper bound. Use §1 at height $H=E-13$. The first four general planes span since $H\le4B$. Consequently HIGHER §3 applies with four lifting slots and the present core in place of its private-row construction: $13\le\min(11+6-2,8+6-1)$, $(8-1)6\ge13$, $T=\lfloor B/4\rfloor\ge16\ge6$, and $(11-8)T\ge48\ge47=(11-1)6-13$. Explicitly, SECOND §3.1 gives the marked scalar basis with at most $T$ unmarked products on each of three spare rows. For each $x=e_j+x_0$ there, the map $\sum_{i=1}^4(F_{x_0}+\lambda F_i)v_i$ is onto for general $\lambda$ by the leading term of a full minor of the first four row maps. The independent-slot open holds simultaneously since $4T\le B$. The prescriptions on the spare rows and genuine kernel lifts of HIGHER §3 thus realize the joint records; only the core changed. In particular the mandatory cross cells are preserved.

For small contacts HIGHER (2) applies since $\lceil E/(b-1)\rceil\le4\le k+1$, $u>1$. It would force
$$
 6<Q+1+\max(U,1/u)\le11/3+1+79/74<6.
$$
For large contacts, $(74/79)u-1-(14/79)(u^2-1)$ is concave and positive at both $8/5$ and $8/3$. This proves HIGHER (3), since $a+k-3=14$, $L\ge79$. But
$$
 6\eta=6(b-10)/(b-5)\ge72/13>121/24>Q^2/(Q-1).
$$
This contradicts the strict necessary large-contact bound. The two cases exhaust the actual defect family at either support, proving the wide upper flank.

## 3. Exact partition of what remains

Use the known short/diagonal theorem, FIRST_GAP and SECOND_GAP to remove $c\le L+2$, and THIRD for $E\le3b$. For $b\ge600,\ L+3\le c\le2L-6$ combine NINE_TWENTYFOUR with the upper seam extension at $c-L=3b/4$. Section 2 covers $b\ge70,\ c\ge2L-5$ with $E>3b$. The remaining two ranges are disjoint:

* $11\le b\le69$, all $c\ge L+3$ with $E>3b$ in the strict H3 range, **including** the upper flank at $65\le b\le69$;
* $70\le b\le599$, $L+3\le c\le2L-6$. Here $E>3b$ automatically.

The small-width replay independently enumerates all $c$ and checks that the constant-$E$ intervals coincide with
$$
 \big[\max(L+3,\lfloor(R-1)L/(E+1)\rfloor+1),
       \ \min(10(b-1)-1,\lfloor RL/E\rfloor)\big],
 \quad 3b<E<11b/2 .
$$
Use the frozen THIRD classifier and terminal-run projection as in the narrow nine-/ten-row argument. Its remaining maximum in each interval is tested by the complete NINE_TEN §1 scalar method (both MIX and REP, rotations, charged fallback) and then, when needed, the verified SECTOR test in NINE_TEN §2. These are the general sufficient tests of GATES §§1–3 and the cited refinements with their actual common realization hypotheses, not the old restricted numerical counts. The GATES range starts at five owners. The deficient-core variant tests $p_u\ge2d_u$, deficit at most $d_{u+1}+1$, $p_{u+1}\ge\ell_{u+3}$; the MIX subset tests use the smallest supplement and largest load sums as in NINE_TEN. Accepted SECTOR candidates are separately checked by its full 'check'. No JS search cutoff asserts a geometric failure. All relevant floors, ceilings and bounded integer comparisons fit safely in binary64 as in NINE_TEN. The 4,239 intervals representing 4,577 triples give the counts in eleven-summary.log. The remaining 912 maximal labels are precisely the separate actual rank certificates of eleven.log, in the format of BAND. Their total $c(E-L)$ is 6,675,447, their maximum frontier 517, and successful seed counts 795,104,13 at seeds 1,2,3. The same full-rank projection and integer-lifting arguments as in BAND §§1–3 apply throughout each interval.

The middle-width replay tests every one of the 177,815 triples directly by the same NINE_TEN gates, with G49B and the four-owner gate included. It has 16,130 divisible, 1,133 four-owner, 66,303 MIX, 93,884 REP, 64 charged and 294 checked SECTOR cases. The remaining seven are exactly
$$
 (b,c)=(78,92),(108,121),(110,123),(181,196),(183,198),(185,200),(231,244).
$$
Use seven11.py for the seven independent allocations, with the arbitrary-gap **plain ladder and slot-load test** of SECOND_GAP §1. For a transfer of $q$ labels from source $h$ with $p=d_h+1\ge2$, take packets of $p$ until the final size is in $[p,2p-1]$. At the target, assign each packet to distinct least-loaded slots with weight $p$ per label. The verification checks cyclic owner sums, full-neighbor dimensions, destination eligibility, label budgets, packet sizes, derivative delivery and the actual slot-load bound. Minimum slot slack is at least 22; no overflow is needed. The seven computed lines are matched to the exact seven middle-width exceptions. This uses the genuine ladder row degeneration, not a bare allocation count.

Thus every strict format on eleven rows has full critical tangent sum, by the analytic argument and the two finite parts. The nonzero literal minor interpolates on the integer grid of side $2abc+1$ by its total degree bound $2abc$. The dimension lower bound gives generic rank exactly $R$.

## Replay

Use Python 3 with assertions enabled, Node, and C++17:
~~~sh
python3 -B core8.py > core8.check
cmp core8.log core8.check
python3 -B eleven.py ../first-gap-and-widthfree-third eleven.log > eleven.tsv 2> eleven-summary.check
cmp eleven-summary.log eleven-summary.check
python3 -B seven11.py > seven11.check
cmp seven11.log seven11.check
awk '$7=="ladder" {print $1,$2,$6}' eleven.tsv > ladder.expected
awk '{print $1,$2,$3}' seven11.check > ladder.seen
cmp ladder.expected ladder.seen
g++ -std=c++17 -O3 -march=native ../seven-eight-closure/quick.cpp -o eleven-quick
awk '$7=="rank" {print $1,$2,$6}' eleven.tsv | ./eleven-quick > eleven.check
cmp eleven.log eleven.check
~~~
The script hashes the three frozen selector sources before use. It prints the narrow manifest and the seven ladder rows; the complete middle-width ordered index is hashed as ASCII lines 'a b c gate' with a final newline on every row. The C++ source SHA256 is 8788bc98dc930fd9202f46af29414e0591870f8d8adc7d2a7b90cc3aecadc826. The index comparison is not itself a rank check: replay the C++ program as shown.

Frozen seam dependency: [SEAM_9_24](https://github.com/miracleyacchi-lab/open-math-research/blob/5c58829710602c07debca018ee104c7769434c83/Friedland/Workstreams/RECT-H3/2026-12-16/nine-ten-and-core-fans/SEAM_9_24.md).
