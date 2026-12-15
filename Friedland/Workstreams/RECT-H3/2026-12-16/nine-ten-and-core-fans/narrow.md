# Narrow widths through ten rows

**M+C.** In strict rectangular H3 the true critical tangent sum has full rank and admits the bounded integer-grid witness whenever $a\in\{9,10\}$ and $a\le b\le64$. This is a finite, exhaustive result for these widths. In particular the nine-row conclusion is unconditional when combined with the separate wide-nine proof.

References below are under Friedland/Workstreams/RECT-H3/2026-12-16 at e4a9da0519249347ba7059daf27d2121e06b2634. Use first-gap-and-widthfree-third/{FIRST_GAP,THIRD,NINE_TEN,NINE_TWENTYFOUR}.md, six-row-closure/SIX_GATES.md (GATES), and seven-eight-closure/BAND.md with their frozen inputs. Use their general sufficient **tests**, not a numerical theorem outside its scope.

## 1. Exact sieve

The previously established short/diagonal range, FIRST_GAP and THIRD remove $c\le L+1$ and $E\le3b$, where $L=a+b-2,\ R=\lceil abc/(L+c)\rceil,\ E=ab-R$. In the remainder $3b<E<ab/2$, the latter because $c>L$. For fixed $a,b,E$ the precise $c$ interval is
$$
 \max\big(L+2,\lfloor(R-1)L/(E+1)\rfloor+1\big)\le c\le
 \min\big((a-1)(b-1)-1,\lfloor RL/E\rfloor\big).
$$
The program independently reconstructs the same intervals by enumerating $c$, with exact integer division. For each interval:

1. Apply THIRD §§1–3 in the same order as its classifier. Here $E>3b$ in place of its final third-strip application; the positive and divisible predicates and the reduced terminal run are dimension-free under the current standing assumptions, and HIGHER §§1–3 apply to arbitrary heights. In particular $E-L>10$, $R>E$, $D=c-L>0$ and $L<(E-L)^2-2(E-L)$ here. Only the higher-record scalar and integer suffixes actually occur; no external extrapolation of a small-dimensional matrix computation is used.
2. Let $x$ be the largest $c$ still under consideration after the terminal reduced run. If the classifier requests rank, first use GATES §§1,3 with the NINE_TEN §1 deficient-core alternative at $x$. Specifically invoke the frozen JS function with mixing **disabled**, all balanced slack rotations, shifts bounded by 64, accepting only the 'rep' return. The sufficient test is stated for $a\ge5,\ c>L$ with explicit integer margins; these, not the width estimates of NINE_TWENTYFOUR, are tested. In the deficient-core case $p_u\ge2d_u$, $K_{u+3}-p_u+d_u-r_u\le d_{u+1}+1$ and $p_{u+1}\ge\ell_{u+3}$ are enforced, as required for the genuine primary regular tests to fill the missing quotient. Every denominator in the JS checks is positive on a successful branch, and the bounded expression sizes, far below $2^{53}$, ensure exact floor and ceiling comparisons here.
3. Otherwise use the verified SECTOR gate of NINE_TEN §2. The Python candidate generator is only a search. Every accepted allocation is passed through its independent 'check', testing the full chart, owner and target hypotheses, eligible group sizes, private widths and pooled inequality. The proof of that gate uses only the tested hypotheses and the genuine SECTOR/CUBEROOT lift. There is no $b\ge65$ or $t\le3b/4$ requirement on this local-to-global implication; those bounded the old enumeration.
4. If still undecided, invoke the actual GF(1009) pair and banded Gale certificate of BAND §§1–3 at $x$ only. Its field rank yields a nonvanishing literal tangent minor in characteristic zero by integer lifting. The projection of a full list of tangents to a smaller third coordinate space still spans; one may choose a general projection so no third factor vanishes. The critical $R$ stays fixed within the interval. This projects each successful maximum witness, scalar or computational, down to all smaller entries of its interval. For each dimension use integer interpolation on the nonzero minor separately; the degree bound $2abc$ is for that dimension, not the interval maximum.

## 2. Results

The 2,237 and 2,985 constant-$E$ intervals contain 2,268 and 3,143 strict triples respectively. On nine rows the classifier finishes 193 divisible, 402 positive and 58 reduced intervals; GATES finishes 600, SECTOR 537, and the banded test the remaining 447. On ten rows the respective counts are 498 divisible, 613 positive, 38 reduced, additionally 40 higher-integer and 161 higher-scalar, then 544 GATES, 411 SECTOR and 680 banded. Thus the finite field step uses 1,127 witnesses, not a rank computation at every input.

For nine rows the successful seeds 1/2/3 occur 382/57/8 times, maximum frontier 410 and sum of $c(E-L)$ equal to 2,722,201. For ten rows these are 589/79/12, 398 and 4,683,068. The recorded rows have fields $a,b,c,E,$ seed, lag, peak, $c(E-L)$ with the same deterministic coordinate generator and iteration as the archived quick.cpp. No conjectural random-success estimate is used.

## 3. Replay

From the individual package directory with Python 3 (assertions enabled), Node and C++17:

~~~sh
F=../first-gap-and-widthfree-third
python3 -B narrow.py "$F" nine.log ten.log > narrow.tsv 2> narrow.check
cmp narrow.log narrow.check
g++ -std=c++17 -O3 -march=native ../seven-eight-closure/quick.cpp -o narrow-quick
awk '$1==9 && $7=="rank" {print $1,$2,$6}' narrow.tsv | ./narrow-quick > nine.check
cmp nine.log nine.check
awk '$1==10 && $7=="rank" {print $1,$2,$6}' narrow.tsv | ./narrow-quick > ten.check
cmp ten.log ten.check
~~~

The input script pins the exact SHA256s of the three frozen scalar sources. The archived quick.cpp has SHA256 8788bc98dc930fd9202f46af29414e0591870f8d8adc7d2a7b90cc3aecadc826. The TSV has fields $a,b,E,c_{\rm lo},c_{\rm hi},x,$ method, record count, reserve. The optional log arguments perform index, seed, lag and column checks only; **the two C++ replays certify the ranks**.
