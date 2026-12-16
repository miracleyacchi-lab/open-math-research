# Twelve rows: exact bounded complement and assembly

**M+C.** For $a=12$ and all integers $12\le b<c<11(b-1)$, the actual affine tangent spaces of
$$
                  R=\left\lceil\frac{12bc}{b+c+10}\right\rceil
$$
general rank-one tensors span the $12bc$-space. The corresponding bounded integer-grid witness exists. Write $L=b+10$, $E=12b-R$, and $t=c-L$.

## 1. Disjoint routing and dependency boundary

Under Friedland/Workstreams/RECT-H3/2026-12-16 at 43bae3607abe7242e4c23cc53e7fd4f7fe8072a9 use the short and diagonal inputs and the first through fourth gap results summarized by eleven-hundred-and-fourth-gap/PROOF.md; first-gap-and-widthfree-third/{THIRD,NINE_TEN,NINE_TWENTYFOUR}.md; six-row-closure/SIX_GATES.md (GATES), seven-eight-closure/BAND.md; and nine-ten-and-core-fans/SEAM_9_24.md with their pinned inputs. In this package use FOUR_SLOTS and the $a=12$ specialization of NEAR12. We use only the original sufficient gates of NINE_TEN, not a purported enlargement of its numerical conclusion to twelve rows.

* For $t\le4$ use the short, diagonal and four gap results. For $t\ge5$ and $E\le3b$ use THIRD.
* For $t\ge5,\ E>3b$ and $b\ge62,\ c\ge2L-5$, use FOUR_SLOTS. This is a proof for unbounded $b$ via the core and simultaneous lift, not one rank test per width.
* At $b\ge600,\ 5\le t\le L-6$ combine NINE_TWENTYFOUR and the upper seam at $3b/4$. For $65\le b\le599,\ 5\le t\le L-6$ use NEAR12. The latter range contains exactly $\sum_{b=65}^{599}b=177620$ triples since $L=b+10$. Here $E>3b$ automatically.
* Exactly the following bounded region remains:
$$
 12\le b\le64,\qquad c\ge L+5,\qquad E>3b,\qquad
                 (b\le61\ \text{or}\ c\le2L-6).           \tag{1}
$$
The strict upper bound on $c$ always applies. No interpolation between adjacent seams is assumed.

## 2. Exact selector and its independent checks

For each $b$ in (1) enumerate $3b<E<6b$. The upper inequality follows from $c>L$. With $R=12b-E$ the exact $c$ interval is
$$
 \max\{L+5,\lfloor(R-1)L/(E+1)\rfloor+1\}
 \le c\le \min\{11(b-1)-1,\lfloor RL/E\rfloor\},
$$
cut off also at $2L-6$ when $b\ge62$. The script independently enumerates $c$ in (1) using the critical ceiling and matches every interval and its multiplicity. Thus there are 4,039 nonempty intervals containing 4,532 triples. Their manifest columns are $a,b,E,c_{\rm lo},c_{\rm hi},x,$ gate, record count, reserve. The $x$ field is the classifier's test endpoint, or zero for a fully reduced interval.

On these intervals apply THIRD §§1–3, using the general record and contact tests there and in HIGHER, in exactly the archived classifier order. Its previous restriction $E\le3b$ delimited the target strip; the tests themselves here use $R>E,\ E-L>10,\ L<(E-L)^2-2(E-L),\ c>L$. The actual successful branches are 512 divisible, 822 positive, 49 reduced, 27 higher-integer and 507 higher-scalar.

Apply the GATES §§1–3 constructions at the remaining endpoints $x$, with NINE_TEN §1's sorted supplement bounds, deficient-core variant and alternative slack placement. Next, NINE_TEN §2's SECTOR gate uses only the tested conditions on the chart and the allocation. All accepted candidates pass its independent 'check'. The respective counts are 295 MIX, 504 REP, 142 charged and 71 SECTOR. No search cutoff implies geometric failure. The separate audit12.py extracts the successful $y$ and slack vectors and verifies their cyclic equations, chart, rank lower bounds, whole-slot and sorted subset conditions, projected or repeated foreground condition, and symmetric completion as applicable in independent Python integer arithmetic. It also recomputes the SECTOR inequalities. There are 45 charged MIX and 97 charged REP, with 148 deficient donors and no smaller REP endpoint used. Thus the use of these arguments is not based on budget equality alone.

## 3. Actual tangent certificates

Exactly 1,110 maximum-$c$ representatives remain. For each, twelve.log gives the BAND certificate data $a,b,c,E,$ seed, lag, peak, $c(E-L)$. This is the frozen genuine product and banded conormal calculation of BAND §§1–3 over GF(1009), not a rank heuristic. All certificates succeeded, with total $c(E-L)$ equal to 10,313,240, maximum frontier 455 and seed counts 969/111/30 at seeds 1/2/3. The log index is matched term by term to the sieve; the C++ replay, not that index check, proves the ranks.

A full row minor modulo 1009 of the literal tangent map gives a nonzero integer minor after lifting. With $b,E$ fixed, $R$ is constant; projecting a full sum of actual tangents at the tested endpoint onto any smaller third dimension in the interval still gives a full sum. Use a general projection to avoid vanishing third factors. Any terminal reduced run has already been separately proved. Hence every triple in (1) is covered. In each format a nonzero full minor has total degree at most $2abc$; interpolate on $\{0,\ldots,2abc\}$ coordinatewise for the required bounded integer point. The dimension lower bound supplies the reverse generic-rank inequality. The inclusive endpoint uses the earlier separate boundary theorem.

## Replay

Use Python 3 with assertions enabled, Node and GNU C++17. From this package:
~~~sh
F=../first-gap-and-widthfree-third
python3 -B extra8.py > extra8.check
cmp extra8.log extra8.check
python3 -B twelve.py "$F" twelve.log > twelve.tsv 2> twelve-summary.check
cmp twelve-summary.log twelve-summary.check
python3 -B audit12.py "$F" > audit12.check
cmp audit12.log audit12.check
awk '$7=="rank" {print $1,$2,$6}' twelve.tsv > targets12.check
cmp targets12.txt targets12.check
g++ -std=c++17 -O3 -march=native ../seven-eight-closure/quick.cpp -o twelve-quick
./twelve-quick < targets12.check > twelve.check
cmp twelve.log twelve.check
~~~
The SHA256s of the archived three scalar inputs are checked by both programs. The archived quick.cpp SHA256 is 8788bc98dc930fd9202f46af29414e0591870f8d8adc7d2a7b90cc3aecadc826. The auxiliary and rank-one calculations have different purposes; neither alone proves every width.
