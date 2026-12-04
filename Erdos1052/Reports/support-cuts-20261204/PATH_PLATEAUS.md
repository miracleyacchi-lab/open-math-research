# A length–transfer theorem for genuine binary-rooted prime paths

Let $2^a+1=Cp_0$, where $C$ is an odd positive integer and $p_0$ is an ordinary prime (odd, different from 5). Suppose that $p_i+1=2^{h_i}5^{w_i}p_{i+1}$ along a unary path with $h_i\ge1$, $w_i\ge0$. All inspected rows $p_i$ must be primes. The final child can be an ordinary prime or the symbol $1$ for a genuine terminal row. Let $H=\sum h_i$ and $W=\sum w_i$ over these rows. No hypothesis on the other components, on $e$, or on residue classes beyond primality is imposed.

**Theorem.** For every fixed $C$, there is an effective $K_C$ with
$$H\le K_C5^{W/3}.$$
There is also a completely elementary, computation-free bound $H\ll_C5^{\theta W}$ with $\theta=\log_2((1+\sqrt5)/2)$. On a complete single path $a\le \log_2 C+H+W\log_2 5$. Thus for fixed $C$ such a path requires $W\ge3\log_5 a-O_C(1)$. For variable $C$ and all parities we prove the uniform refinement
$$H\ll C^{5/4}\log(2C)+(C5^W)^{1/3}.$$
In particular, for every fixed $\delta>0$, along a complete single path with $C\le a^{4/5-\delta}$ one has $W\ge3\log_5 a-\log_5 C-O(1)$ as $a\to\infty$. These bounds leave paths paying the required transfer.

The earlier [gap automaton](../../Research/2026-12-02/gap-automaton/README.md) obtained the golden-ratio exponent for a single charged Aurifeuillean half in the odd-$e$ problem. Its numerator has a different form. Here the numerator is $2^a+1$, the complementary factor is an arbitrary fixed $C$, and all parities are included. The finite-state estimate below improves the exponent in this setting. The [earlier one-leaf periodic argument](../../Research/2026-12-01/one-leaf-binary-periodic/README.md) is relevant to the low transfer levels.

## Lifting each primality condition to every intervening bit

At a row after prefix costs $H_0,T$ write $n=a-H_0$, $D=C5^T$. With $A=2^{H_0}5^T$ and $B$ as in [the affine prefix formula](UNARY_PATH.md), put $U=(1+CB)/2^{H_0}$. At a row start $H_0<a$ because its ordinary label $p\ge3$ gives $2^a+1=C(Ap-B)>2CA$. Then
$$Dp=2^n+U,\qquad 0<U\le D.$$
Integrality follows from this displayed identity and $n\ge1$. The upper bound uses $B\le A-1$. The carry is odd since $D,p$ are odd. For $D>1$ it is the unique representative of $-2^n$ strictly between 0 and $D$. Thus $p=\lceil 2^n/D\rceil$. For $D=1$ the correct integer formula is $p=2^n+1$.

A row beginning at $n$ and costing $h$ accounts for the bits $n-h<v\le n$. Consecutive rows at a fixed $T$ account for one interval. If $v>\log_2(4D)$ then $n\ge v$ and $2^n>2D\ge U+D$. Hence $h=v_2(U+D)<n$. For $0<j<h$, the even integer $(U+D)/2^j$ belongs to $(0,D)$ when $D>1$ and represents $-2^{n-j}$ modulo $D$. The skipped bit has even ceiling, because $D\lceil2^{n-j}/D\rceil=2^{n-j}+(U+D)/2^j$. Every high odd ceiling therefore belongs to an actual prime row. With $D=1$ every high row costs one bit. The bottom endpoint after a terminal row satisfies $a-H\ge-1$ because $p_0=A-B\ge A/2$ for a final multiplier at least 4 ($B<2A/m_{\rm last}$). Thus each plateau has only $O(1+\log D)$ low bits unaccounted for by the high-odd-ceiling rule.

## Orbit obstruction and the effective fixed-cofactor bound

At sufficiently high bits ($2^v>5D$, $D>1$), an odd ceiling cannot be a multiple of 3 or 5. Put
$$x_v=\frac{2^{v-1}\bmod 15D}{15D}.$$
The successive $x_v$ follow doubling modulo 1 and have period $d_*=\operatorname{ord}_{15D}(2)$. If $(j-1)/30<x_v<j/30$ then $\lceil2^v/D\rceil\equiv j\pmod{30}$. Endpoints at $j/30$ cannot occur here, since $D>1$ is odd and $D\nmid 2^v$. The forbidden cells have $j\in\{3,5,9,15,21,25,27\}$.

Use the dyadic cylinders of width $2^{-12}$ which fit wholly within one forbidden cell (open endpoints in the interior of an orbit pose no ambiguity). With $M=4096$, cylinder $u$ is forbidden when $\lfloor30u/M\rfloor+1=\lceil30(u+1)/M\rceil$ belongs to the displayed list. Let $V_0(j)=1$ for $0\le j<2048$ and
$$V_{t+1}(j)=\sum_{s\in\{0,1\}:\;2j+s\ {\rm allowed}}V_t((2j+s)\bmod2048).$$
Here $V_t(j)$ counts admissible extensions of the eleven-bit state $j$ by $t$ bits. Exact integer arithmetic gives
$$\max_j V_{300}(j)=21425553783250743092571030550081733492424780487855<2^{165}.$$
Thus the number of admissible length-$k$ words is at most $K2^{11k/20}$ for an absolute $K$ by partition into blocks of 300 bits.

The same calculation with $x_v=(2^{v-1}\bmod105D)/(105D)$, modulus 210, cylinder width $2^{-15}$ and $2^{14}$ states excludes every odd ceiling divisible by 3, 5 or 7 at $2^v>7D$. For this calculation the forbidden residue indices are the odd $j\in[1,210]$ with $\gcd(j,210)>1$. With these substitutions the recurrence gives
$$\max_j V_{300}(j)=1038069884247554318548647726330071463339233795<2^{150}.$$
Hence the number of allowable length-$k$ words is $O(2^{k/2})$, with an absolute constant.

Take $k=1+\lceil\log_2(105D)\rceil$. Distinct orbit points have distinct first $k$ bits. In an avoiding run of $L$ consecutive iterates, its first $\max(0,L-k)$ starting positions have admissible $k$-bit prefixes. At least $\min(d_*,\max(0,L-k))$ of the positions are distinct, where now $d_*=\operatorname{ord}_{105D}(2)$. Once $d_*>K 2^{k/2}$ we obtain $L\le k+K 2^{k/2}$. This condition holds for $T$ sufficiently large in terms of $C$, since $5^{T+1}\mid105D$ and $\operatorname{ord}_{5^{T+1}}(2)=4\cdot 5^{T}$. Therefore each such plateau has length $O(\sqrt{C5^T})$.

For a short proof with no finite computation, use $3D$ in the denominator of the fractional orbit. The cylinder $[3/8,1/2)$ is forbidden because it gives an odd ceiling congruent to 3 modulo 6. Words avoiding 011 consist of an initial string of ones, and then a suffix without consecutive ones, so their number is $O(\phi^k)$, $\phi=(1+\sqrt5)/2$. The same injection gives exponent $\log_2\phi$.

A sharper count follows directly on the ceiling residues. For $D>1$, write $c_v=\lceil2^v/D\rceil$, $r_v=Dc_v-2^v\in(0,D)$. Then $b_v=\lfloor2r_v/D\rfloor\in\{0,1\}$ satisfies
$$c_{v+1}=2c_v-b_v,\qquad r_{v+1}=2r_v-Db_v.$$
Thus the first $k=\lceil\log_2 D\rceil$ bits distinguish all distinct $r_v$. On a plateau at $2^v>13D$, an odd next ceiling is a prime greater than 13. With $M=30030=2\cdot3\cdot5\cdot7\cdot11\cdot13$ define $A_0(x)=1$ and, with indices reduced modulo $M$,
$$A_{i+1}(x)=A_i(2x)+{\bf1}_{\gcd(2x-1,M)=1}A_i(2x-1).$$
The maximum of $A_{300}$ is exactly $12127970047629005355572425068<2^{100}$. Splitting into blocks bounds the number of $k$-bit extensions from any starting residue by $O(2^{k/3})$. The fixed $M$ possible residues give the same order for their union. At least $\min(\operatorname{ord}_D2,\max(0,L-k))$ distinct remainders occur among the initial windows of an avoiding interval of length $L$. It follows that either $\operatorname{ord}_D2\ll D^{1/3}$ or the plateau has length $O(D^{1/3})$, including its $O(\log(2D))$ low bits. For fixed $C$, $\operatorname{ord}_{C5^T}2\ge4\cdot5^{T-1}$ for $T\ge1$, so the latter estimate applies for all sufficiently large $T$. This gives the stated $1/3$ in place of $1/2$.

For each remaining $T$ there is an effective bound even when an entire orbit might avoid the selected intervals. For $D>1$ set $d=\operatorname{ord}_D(2)$, $r=(2^{d+1}+D-2)/D$. This is an odd integer $>1$. On $v\equiv d+1\pmod{\operatorname{ord}_{Dr}(2)}$ the ceiling $(2^v+D-2)/D$ is an odd multiple of $r$, and exceeds $r$ for $2^v>2Dr$. Thus every high enough interval longer than this period is interrupted. For $D=1$, the high labels would be $2^v+1$, composite at every odd $v\ge3$. Summing the finitely many low-level bounds and the geometric series over all higher $T\le W$ proves the theorem.

## A short-period trap giving a uniform estimate for growing cofactors

For an odd $D>1$ let $k=\lceil\log_2 D\rceil$, $\Delta=2D-2^k$. Then $2\le\Delta<D$. Let $j$ be the first index with $2^j\Delta>D$. We have $1\le j\le k-1$ and $1<2^j\Delta/D<2$ because $D\nmid2^j\Delta$. Therefore
$$\left\lceil\frac{2^{k+j}}D\right\rceil=r=2^{j+1}-1.$$
Let $g=\gcd(D,r)$. As $2^{j+1}\equiv1\pmod r$ we have $g\mid\Delta+2^{k-j-1}<2\Delta$. Also $g\le r<4D/\Delta$, giving $g<\sqrt{8D}$. Write $d=\operatorname{ord}_D2$. Then $2^{d(j+1)}-1$ is divisible by $\operatorname{lcm}(D,r)$. For every prime dividing $g$, odd-prime lifting raises its valuation by $v_p(g)$ when the exponent is multiplied by $g$. Thus $\operatorname{ord}_{Dr}2\mid d(j+1)g$.

At every $v\equiv k+j\pmod{\operatorname{ord}_{Dr}2}$ the ceiling is again an odd multiple of $r$: its difference from $r$ is an integer multiple of $r$, even as a difference of two even powers divided by odd $D$. It is composite when $2^v>2Dr$. Consequently each plateau consumes $O(d\sqrt D\log(2D))$ bits, including the low bits. This periodic trap also supplies an elementary upper bound independent of the previous finite-state computation.

Apply this only to the low-order case $d\ll D^{1/3}$, whose cost per plateau is $O(D^{5/6}\log(2D))$. Since $4\cdot5^{T-1}\le d$ for $T\ge1$, we have $5^T\ll C^{1/2}$ and $D\ll C^{3/2}$ (also for $T=0$). The geometric sum over this set of plateaus is $O(C^{5/4}\log(2C))$. All other plateaus together cost $O((C5^W)^{1/3})$. If $C\le a^{4/5-\delta}$ then $C^{5/4}\log(2C)=o(a)$. In the complete path estimate either $W\log_25\ge a/2$ already or $H\gg a$, which yields the stated transfer lower bound.

## Allowing any number of side branches on the chosen path

In an arbitrary binary source forest choose one ordinary child at each step until the endpoint of the path. At an internal step let $u_i$ be the product of the ordinary siblings of the chosen child, counted with multiplicity. Then $p_i+1=2^{h_i}5^{w_i}u_i p_{i+1}$. At a terminal row put $u_i=p_{i+1}=1$. Set $C_i=C\prod_{j<i}u_j$, $C_*=C\prod_j u_j$ and $D_i=C_i5^{T_i}$ where $T_i$ is the five-expenditure before row $i$. For this general path we still have
$$ H_{\rm path}\ll C_*^{5/4}\log(2C_*)+(C_*5^{W_{\rm path}})^{1/3}.$$
In particular, any full path with $C_*\le a^{4/5-\delta}$ requires $W_{\rm path}\ge3\log_5 a-\log_5 C_*-O(1)$ for sufficiently large $a$. The side factors can come from unboundedly many rows and the argument does not use squarefreeness.

Indeed the affine identity with multipliers $2^{h_i}5^{w_i}u_i$ still gives $D_i p_i=2^{a-H_i}+U_i$ with $0<U_i\le D_i$. Within a row, the intermediate-bit argument uses only $v_2(p_i+1)=h_i$. Each change of $D_i$ multiplies it by at least 3, including changes with $w_i=0$. Each low-period plateau has $D_i\ll C_i^{3/2}\le C_*^{3/2}$, and the sum of its $O(D_i^{5/6}\log(2D_i))$ bounds over these geometrically spaced values is $O(C_*^{5/4}\log(2C_*))$. The other bounds sum to $O((C_*5^{W_{\rm path}})^{1/3})$. Finally a path ending in a terminal row satisfies $2^a\le C_*2^{H_{\rm path}}5^{W_{\rm path}}$ by the same affine identity. The number of branching rows by itself gives no estimate of their product $C_*$.

## Variable compatible cofactors

When $a\equiv2\pmod4$ there is a separate explicit bound
$$H\le 25s d_C 5^W,$$
where $d_C=\operatorname{ord}_C(2)$ (use $1$ at $C=1$) and $s$ is any odd prime not dividing $5d_C$. In fact, $2^{a5^T}\equiv-1\pmod{D}$ for $D=C5^T$. The part of $C$ prime to 5 divides $2^a+1$, while lifting the exponent at 5 contributes $T$ more factors of 5. Further, $d_T=\operatorname{ord}_{D}(2)$ divides $4d_C5^T$ by the elementary orders modulo prime powers (use $d_T=1$ for $D=1$). There is one residue of $v$ modulo $sd_T$ with $2^v\equiv-1\pmod D$ and $s\mid v$, by coprimality. At these bits the ceiling is the odd integer $(2^v+1)/D$, including the $D=1$ convention. If $v>s\lceil\log_2(2D)\rceil$, both factors in
$$2^v+1=(2^{v/s}+1)\frac{2^v+1}{2^{v/s}+1}$$
exceed $D$. Upon division by $D$ each factor retains a divisor $>1$. Hence such a bit is forbidden. Each plateau has length at most $sd_T+s\lceil\log_2(2D)\rceil+2\le5sd_T$, using $D\le2^{d_T}-1$ for $D>1$. Summation gives the displayed bound. Only a uniform bound on $\operatorname{ord}_C2$, rather than the size of $C$, is needed here.

For example, let $b\equiv2\pmod4$ and $q$ be odd. Suppose $(2^{bq}+1)/(2^b+1)=5^x p_0$ has exactly one ordinary source prime and its component is one complete prime path. Use $C=(2^b+1)5^x$, so $d_C\mid 2b5^x$ by lifting the exponent at 5. If $X=x+W$ is the entire transfer in the quotient then $bq\le\log_2(2^b+1)+H+X\log_25$, hence $q\le60s5^X$ for any odd prime $s\nmid10b$. This estimate permits $b$ to vary.

## Stronger ordered charge bound for ordinary endpoints

In the preceding carry identity for a prefix ending at an ordinary prime, $0<U_i=(1+CB_i)/2^{H_i}\le C5^{W_{i-1}}$ because $B_i<2A_{i-1}$ and $h_i\ge1$. If $W_i>0$, then $5\nmid U_i$ and $5^{W_i}\mid 2^{a-H_i}+U_i$. The quantitative 5-adic two-log bound used in [CROSS_TRANSFER](../joint-budgets-20261204/CROSS_TRANSFER.md) therefore gives
$$ W_i\ll\log(2a)(1+\log C+W_{i-1}).$$
For $U_i=1$, the elementary order of 2 modulo powers of 5 suffices. There is no preceding dyadic-cost term, so arbitrarily long zero-charge stretches cannot weaken this *upper* restriction on the next large charge. In particular $j$ positive rows on an ordinary-ended prefix have cumulative transfer at most $(1+\log C)(1+K\log(2a))^j$ for an absolute $K$. This direction complements the path-length theorem. Neither result rules out many dispersed transfers.

[The reproducible verifier](verify_path_plateaus.py) checks 701 genuine unary rows and 1,215 bit positions in the 195 certified binary sources, including the five known solutions' applicable binary projections. It independently calculates both automaton maxima from the definition of the forbidden interval. [Exact output](PATH_PLATEAU_LOG.txt).
