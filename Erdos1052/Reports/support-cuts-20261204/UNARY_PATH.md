# How much of a transfer path can the source exponent determine?

Let an ordinary row satisfy $p_i+1=m_ip_{i+1}$ with $m_i=2^{h_i}5^{w_i}$ and $h_i\ge1$. Set $A_i=\prod_{s=1}^i m_s$, $A_0=1$, $B_i=\sum_{s=0}^{i-1}A_s$. Then
$$
p_1=A_i p_{i+1}-B_i,\qquad A_{i-1}\le B_i<2A_{i-1}.
$$
In particular $A_i(p_{i+1}-1)<p_1<A_i p_{i+1}$. This corrects the direction of the proposed size inequality. Only source roots need actually divide a source; a subsegment further down the tree has different affine data. The estimates below do not impose a bound on either exceptional residue class.

## A dyadic cost for the first peak of a unary path

Start at an actual prime divisor $p_1$ of $b^t+1$, with $b=2$ or $5$, and $C=(b^t+1)/p_1$. Take $k$ unary steps and put $H_i=\sum_{j\le i}h_j$, $W_i=\sum_{j\le i}w_j$. The identity gives
$$5^{W_i}\mid b^t+1+CB_i.$$
For $b=5$ the self-return budget gives $W_i\le t$ in any exact H2 forest, so the divisibility implies
$$5^{w_i}\le 2C\,2^{H_{i-1}}+1.$$
This holds even with arbitrarily large preceding five-adic charges. In particular if the largest charge is first attained at position $j$, then
$$W_k\log5\le k\big(\log(2C+1)+H_{j-1}\log2\big).$$
Without any restriction on the position of peaks it gives the ordered bound $W_k\log5\le k\log(2C+1)+(\log2)\sum_{i<k}(k-i)h_i$. Only the part of the dyadic spending already incurred can finance the next large five-charge. Downstream dyadic charges do not contribute to this bound.

For $b=2$ the same divisibility and Yu's quantitative theorem at 5 give
$$W_i\ll \log(2t)\,[1+\log C+H_{i-1}+W_{i-1}].$$
Indeed with $D=1+CB_i$, either $D\ge2^t$, in which case the bound follows from $5^{W_i}\le A_i\le2^t+1$ for ordinary endpoints $p_{i+1}\ge3$, or $5\nmid D$ and one applies the two-log estimate to $2^t/(-D)-1$. If $W_i=0$ nothing needs checking. Use $B_i<2A_{i-1}$. Consequently a path on which a peak already at its root dominates all subsequent charges satisfies $W_k\ll k\log(2t)(1+\log C)$. These are necessary conditions, and neither arbitrary source cofactors nor late first peaks are bounded here. [Quantitative valuation estimate used in the previous report](../joint-budgets-20261204/CROSS_TRANSFER.md).

## Uniform counting theorem for bounded branching, without a bound on path length

Take the ordinary binary-source forest **alone**, with no ordinary multiplicities greater than one, and initial direct charge $w_0=v_5(2^a+1)$. For a threshold $s\ge1$, stop just before an ordinary row when the five-adic charges on its path from the source, *including that row and the direct charge*, first reach $s$. The other rows above this boundary are called visible. Let $h_s$ be the sum of their dyadic charges, and let $L\ge1$ be an upper bound on the number of terminal vertices in the ordinary binary forest. If the direct charge reaches $s$, take $h_s=0$ and cut at the source itself.

For **every interval of $Y$ consecutive positive indices**, with $s=1+\lceil\log_5 Y\rceil$, the number of such $a$ for which $h_s\le h$ is at most
$$
 \boxed{1+2\cdot9^h\binom{L(s-1)+h+1}{h+1}.}                            \tag{1}
$$
The bound is independent of the positions of branches, the total number of levels, the largest dyadic charge below the cut, and all charge values and lengths beyond it. For any fixed $L$ and $\epsilon>0$, there is $c(L,\epsilon)>0$ such that there are $O_{L,\epsilon}(Y^\epsilon)$ such $a$ with $h_s\le c(L,\epsilon)\log Y$. In particular a cost $o(\log Y)$ and bounded binary width permit only $Y^{o(1)}$ candidate exponents, uniformly in the position of the interval. This is stronger than merely bounding total dyadic cost: the amount spent below the visibility threshold in the actual forest may be arbitrarily large. It does not prove that the remaining indices are finite.

**Proof.** Replacing each cut ordinary row by $-1$ changes the evaluated source by a multiple of $5^s$. Indeed the difference at that row is divisible by its $5^{w}$ multiplier, and along the unique path back to the root each unchanged ancestor introduces its own multiplier. Replacements can be done successively, with the other child factors arbitrary integers. If the cut is at the source use zero. The resulting signed integer $K$ thus satisfies $2^a\equiv K-1\pmod{5^s}$. For a fixed $K$ there is at most one possible exponent in the interval: the order is $4\cdot5^{s-1}$, since $2$ has order 4 modulo 5 and $v_5(2^{4t}-1)=1+v_5(t)$ by odd-prime lifting.

With $n$ retained ordinary rows, a plane forest shape has at most $4^n$ possibilities (add a source vertex and use balanced parentheses). The virtual source and each retained vertex store one sign for the parity of their cut children. There are $2^{n+1}$ potential sign choices; the removed children carry no further data. There are $\binom{h}{n}$ ways to assign $n$ positive dyadic charges summing to at most $h$. Each retained row can be assigned to any terminal descendant in the original forest. For each terminal, the sum of all assigned five-charges is strictly less than $s$, since the assigned rows are a subset of the retained path. Include the source charge by assigning it to a terminal as well; an empty forest needs only one virtual terminal. Thus the total visible five-charge including the source is at most $L(s-1)$. The number of assignments to the $n+1$ rows is at most $\binom{L(s-1)+n+1}{n+1}$. These data suffice to evaluate $K$ exactly. Summing $4^n2^{n+1}\binom hn$ over $0\le n\le h$ proves (1), allowing one more code for the source cut. The sparse conclusion follows from $\binom{d}{k}\le(ed/k)^k$ and $c\log(1/c)\to0$.

The result also compares *any two* numerical solutions: if they have the same signed visible data at level $s$, they either have the same binary exponent or their binary exponents differ by a multiple of $4\cdot5^{s-1}$. Neither argument requires identifying the other source.

### Detecting one charged unary segment without bounding the other branches

There is a local form of (1) which removes the width assumption on the other source components. Suppose a unary path begins at a binary root $p_1$, reaches cumulative charge at least $s$ for the first time at row $i$, and has $H_{i-1}\le h$. Let $\mathcal C$ be a prescribed set of residues modulo $5^s$ containing its cofactor $C=(2^a+1)/p_1$. In every interval of $Y$ consecutive indices the number of possible $a$ is at most
$$
 |\mathcal C|\left\lceil\frac{Y}{4\cdot5^{s-1}}\right\rceil
       2^h\binom{s-1+h}{h}.                                                    \tag{2}
$$
No period of the multiplier word or limit on the number of its different letters is assumed. Indeed $2^a\equiv-1-CB_i\bmod 5^s$. There are precisely $i-1$ multipliers entering $B_i$, with total positive dyadic charge at most $h$ and nonnegative five charge at most $s-1$. For $i-1=r$ the corresponding number of ordered possibilities is at most $\binom hr\binom{s-1+r}{r}$; sum over $r$. In particular if $s=1+\lceil\log_5Y\rceil$ and $|\mathcal C|\le Y^\delta$, the number of indices at which one such path gathers the full $s$ units before spending $o(\log Y)$ prior dyadic units is at most $Y^{\delta+o(1)}$. There is no small-cofactor assertion for all H2 solutions. For a path starting lower in the forest at $p_1$ with $2^a+1=C p_1-K$ for inherited affine coefficients, replace $-1-CB_i$ by $-1-K-CB_i$ and count allowed residue pairs $(C,K)$ instead.

## Deterministic bound in terms of records visible from the binary source

One can instead count the distinct positive ancestor-record levels, not all the different charge values. Include $w_0$ as the source row. A row is a record if its positive charge strictly exceeds every earlier charge on its path, with the first positive charge on each path a record. Write the distinct record values as $m_1<\cdots<m_j$. Let $X$ be the complete binary five-transfer, $H$ the sum of all ordinary dyadic charges, $G=1+H$. For a collision-free binary source and every sufficiently large $a$, if $j\le J$ for a fixed $J$, then
$$
 1+a\log2-X\log5\gg_J
      a^{1/(J+1)}/(\log(2a))^{J/(J+1)}.
$$
Unlike a restriction on the number of positive charge values, the hypothesis permits arbitrarily many distinct values under an earlier large charge. In a unary binary component the records are precisely the strict top-down maxima.

In the truncation used to prove [the transfer theorem](../joint-budgets-20261204/CROSS_TRANSFER.md), cut each row whose *individual* charge reaches $m_i$, and discard its descendants. This is a different cut from (1). Any retained charge is bounded by $m_{i-1}$ (put $m_0=0$), because the largest charge on its retained path is an earlier record. With $K$ denoting the resulting integer, one has $K\equiv 2^a+1\bmod5^{m_i}$ and $\log(2+|K|)\ll G+(H+1)m_{i-1}$: charge each retained multiplier once, bounding subtraction of one per ordinary row by a factor of two. The quantitative two-log estimate cited above (including the elementary large-height case) gives $m_i\le Q[G+(H+1)m_{i-1}]$, $Q=C_0\log(2a)$. Induction yields $1+m_j\le(1+QG)^j$. There are at most $H+1=G$ charge locations, hence $X\le Gm_j$. Finally $a\ll G+X$ and $1+a\log2-X\log5\asymp G$ by exact source normalization; these also cover the empty record list. This proves the stated bound.

[Integer check of both cuts, actual unary paths and all five known exact controls](verify_unary_path.py) · [results](UNARY_CHECKS.txt).
