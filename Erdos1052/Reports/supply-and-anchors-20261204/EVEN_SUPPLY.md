# A five-adic deficit before the binary source is used

## Domain and parity audit

For any positive $a,e$ let $U_2(a)$ and $U_5(e)$ be the ordinary-prime closures of $2^a+1$ and $5^e+1$. Expand each distinct prime other than 2 and 5 once, by factoring $p+1$. Edges to ordinary primes descend. Define $w_p=v_5(p+1)$, $h_p=v_2(p+1)$, and
$$
 x(a)=v_5(2^a+1)+\sum_{U_2(a)}w_p,\qquad
 d(e)=e-\sum_{U_5(e)}w_p.
$$
If $B_5$ is the actual supply evaluated on the union of the closures, then
$$
 e-B_5=d(e)-x(a)+\sum_{U_2(a)\cap U_5(e)}w_p. \tag{1}
$$
The union expands a shared label only once. These definitions make sense changing either exponent freely, including pairs with repeated ordinary factors or incompatible sources.

In the [preceding even-exponent result](../global-budget-20261204/EVEN.md), $M_5$ refers to the ordinary-child product over **nonbase** true five-roots in an exact balance. The base for $e=2v$ with odd $v$ is the entire $13\to7$ component, with dyadic/5-adic totals $(4,0)$. For $e=4v$, it is $313\to157\to79$ with totals $(6,1)$. For any other five-root the order of 5 divides $2e$ but does not divide $e$. Thus $4\mid p-1$ whenever $e$ is even, giving $h_p=1$, independently of $a$. The identity $Y=H_0+s+H_B$ counts only the five-source component; the equality $Y=\lfloor X\log_2 5\rfloor$ uses exact balance. When $a$ is odd, $3\mid 2^a+1$; in an exact FiveSupport solution $v_3(2^a+1)=1$ and 3 is a binary root. It cannot occur again below the five source. No step in the even-$e$ product bound required even $a$, nor required an extra occurrence of 3. For arbitrary numerical pairs the counting argument with pairwise coprime $J_p$ may fail; the single-source estimate proved below handles those pairs directly. The newer [all-divisor estimate](../all-divisor-order-20261204/README.md) has odd $e$ in its hypotheses and is not used here.

## A lower bound on the single-source deficit

For **every** positive integer $e$ one has
$$
 d(e)\ge1,\qquad e<8d(e)\,5^{d(e)}. \tag{2}
$$
This supplies a signed, one-budget obstruction even when the direct-child product $M_2$ is large.

**Proof.** Put $y=5^e+1$, $U=U_5(e)$, $H=\sum_U h_p$, $W=\sum_U w_p$, $N=|U|$, $d=e-W$. For each $p\in U$ let $c_p$ be its incoming multiplicity from $y$ and from all $q+1,\ q\in U$. Set $D=\prod_U p^{c_p-1}$ and $F=\prod_U(1+1/p)$. Comparing factorizations gives
$$
 5^d=\frac{2^{1+H}D}{(1+5^{-e})F}. \tag{3}
$$
Here $v_2(y)=1$. Since $F\le(4/3)^N$ and $N\le H$, we have
$$
 d\ln5\ge H\ln(3/2)+\ln D+\ln(5/3)>0. \tag{4}
$$

Choose one incoming occurrence for each ordinary vertex. Keep it as an edge from its chosen parent or the source. In all other occurrences replace its symbol by its actual prime value as a fixed integer. The remaining variable occurrences form a forest using every vertex exactly once. In the arithmetic expressions
$$
 y=2E_y\prod_{\text{chosen source roots}}p,\qquad
 p=2^{h_p}5^{w_p}E_p\prod_{\text{chosen children}}q-1
$$
the integer factors satisfy $E_y\prod E_p=D$. This includes repeated factors inside a single $q+1$, repeated source factors and collisions between different suppliers.

Take an integer $m$ equal to one of the positive $w_p$. Then $m\le e$, since $p\le y$ and $5^{w_p}\le(p+1)/2\le5^e$. Replace $5^{w_p}$ by zero wherever $w_p\ge m$, and denote the evaluated source by $y_m$. It is even, and $y_m\equiv y\equiv1\bmod5^m$. Thus $5^m\le|y_m-1|$. Bottom-up majorants, each at least one, give
$$
 |y_m-1|\le
 3(3/2)^N\,2^HD\,5^{\sum_{w_p<m}w_p}. \tag{5}
$$
In detail, majorize each retained node by $(3/2)2^{h_p}E_p5^{w_p{\bf1}_{w_p<m}}\prod_{\rm children}(\text{child majorant})$. Before the factor $3/2$, the product is at least two, so subtracting one in the expression preserves the bound on absolute values even at negative intermediate values. A cut node evaluates to $-1$ and also satisfies this bound. The extra source factor and the final subtraction cost at most three. Now $N\le H$, $\ln3<3\ln(3/2)$ and (4) give $\log_5(3(3/2)^N2^HD)<3d+1$. Ordering positive charges $w_1\le\cdots\le w_r$ in (5) yields
$$
 w_j\le3d+1+\sum_{i<j}w_i,\qquad
 W\le (3d+1)(2^r-1). \tag{6}
$$
Ties only enlarge the right-hand side; for $r=0$ this gives $W=0$.

For the sharper constant we use the [reciprocal bound, equation (2)](../global-budget-20261204/PSEUDOFOREST_BALANCE.md). Its proof works for a single source: the leaf rectangle is unchanged and each extra parent assigned to a child contributes to its surplus count $c_p-1$. With $E=\sum(c_p-1)$ this gives $\ln F\le\sum 1/p<10/9+(13/66)E$. Since $\ln D\ge E\ln3$, one has $F/D<\exp(10/9)$. Equation (3) now yields
$$
 2^r\le2^H\le (3/5)\exp(10/9)5^d<2\cdot5^d .
$$
Inserting this in $e=d+W$ using (6), and $d\ge1$, proves (2).

## Which exponent pairs fail the five-budget test?

Equation (2) gives a computable joint test using only the binary closure. For $x=x(a)$, every pair satisfying $B_5\ge e$ must have
$$
 1\le d(e)\le x,\qquad e<8x5^x. \tag{7}
$$
If an independently forced subset of the shared closure carries charge $z$, $x$ may be replaced by $x-z$ throughout (7). For the binary closure alone define its analogous $H_2,D_2,F_2$. Ordinary-factor cancellation gives the equality
$$
 5^{x(a)}=\frac{(2^a+1)F_2}{2^{H_2}D_2}\le2^a+1,
$$
using $F_2\le(4/3)^{H_2}$. Thus $e\ge8(2^a+1)\log_5(2^a+1)$ implies $B_5<e$ for arbitrary $a,e$ with no forest assumption. More sharply, the same reciprocal estimate with $E_2=\sum(c_p-1)$ gives
$$
 B_5\ge e\quad\Longrightarrow\quad
 e<8\exp(10/9)\,(2^a+1)\log_5(2^a+1)\,
        2^{-H_2}\exp[-(\ln3-13/66)E_2]. \tag{8}
$$
In particular, a large binary child product cannot offset arbitrary losses at binary descendants and repeated arrivals. The coefficient in the elementary asymptotic deficit bound is $\liminf d(e)/\log_5 e\ge1$ by (2). The estimates still leave unbounded regions with $e<8x5^x$.

## Any odd base and a supply constraint with no squarefreeness assumption

Replace 5 throughout the single-source construction by any odd prime $\ell$, and stop at 2 and $\ell$. Here $y=\ell^t+1$, $k=v_2(y)\ge1$, $W=\sum v_\ell(p+1)$, $d=t-W$. We obtain, uniformly in $\ell$,
$$
 d\ge1,\qquad t<80d\,\ell^d. \tag{9}
$$
For details, cancellation gives $\ell^d=2^{k+H}D/((1+\ell^{-t})F)$. As $N\le H$, $F\le(4/3)^H$ and $1+\ell^{-t}\le4/3$, it follows that
$$
 d\ln\ell\ge (k+H)\ln(3/2)+\ln D.
$$
Now $y_m$ is a multiple of $2^k$ and the coefficient in (5) becomes at most $2(3/2)^N 2^{k+H}D$. Its $\ell$-logarithm is at most $1+3d$, as before. Hence $W\le(3d+1)(2^r-1)$.

For a bound on $F/D$ uniform in $\ell$, a possible leaf has form $p=2^h\ell^w-1\ge3$. Using $1/p\le(4/3)/(2^h\ell^w)$ and omitting $(h,w)=(1,0)$ gives a total leaf reciprocal sum at most $(4/3)(\ell/(\ell-1)-1/2)\le4/3$. At each nonleaf designate one ordinary child $q$. A first parent has reciprocal at most $3/(5q)$ since $p\ge2q-1,\ q\ge3$. At most $E$ excess parents each contribute at most $1/5$. Therefore $S=\sum 1/p\le4/3+(3/5)S+E/5$, so $\ln(F/D)\le10/3+(1/2-\ln3)E\le10/3$. We have $2^r\le2^H\le(2/3)\exp(10/3)\ell^d<20\ell^d$. This proves (9), including $t=1$. For a two-source closure at arbitrary $\ell$, (7) holds with $80$ and $\ell$ in place of $8$ and 5.

Finally, let an arbitrary unitary perfect number be given. Use as sources 2 and every odd prime that occurs with exponent at least two. Each other prime occurs exactly once in $\sigma^*(n)=2n$, so its unique parent places it in exactly one source tree when the expansion stops at all sources. For a repeated prime $\ell$ of exponent $t$, let $W_{\ell\leftarrow\ell}$ be the contribution to $v_\ell(\sigma^*(n))$ from the tree of its own source, including the singleton descendants. This ordinary closure is a subset of the closure used in (9): stopping at additional repeated primes can only omit nonnegative charges. Thus
$$
 D_\ell:=t-W_{\ell\leftarrow\ell}\ge1,\qquad
 t<80D_\ell\,\ell^{D_\ell}. \tag{10}
$$
Here $D_\ell$ is exactly the contribution to $v_\ell(\sigma^*(n))$ from all **other** source trees. Equation (10) does not impose a bound on their number. The repeated-source set in this paragraph differs from the broader path-anchor set in the earlier unrestricted finiteness criterion.

## Reproduction and formal scope

[Python verification](verify_deficit.py) verifies the earlier exact factor database and every listed known unitary perfect number. It checks 89 individual prime-base/exponent examples, 114 nontrivial cut evaluations with two parent-selection conventions, 1,408 binary/five pair identities and both repeated odd sources in the known five examples. Integer arithmetic verifies the signed truncation congruence, absolute-value bound, each observed gap, the regrouping of the duplicate factors and the overlap deduction.

[SourceDeficit.lean](SourceDeficit.lean) formalizes three integer implications: the partial-sum doubling bound, the numerical deficit ceiling from the gap and root-count hypotheses, and the deduction of pair failure. The closure construction, the real estimates proving the hypotheses and the arbitrary-base extension are paper proofs. The three declarations compiled and the kernel replay succeeded with Lean 4.33.1; their printed dependencies are propext and Quot.sound. [Replay output](DEFICIT_LEAN_LOG.txt).

## Monotone exclusions from partially explored pairs

Retaining the terms discarded in the passage from (6) to (2) gives a joint certificate. Use a subscript 5 for the quantities in the pure five-source forest, $r_5=\#\{p\in U_5:w_p>0\}$, let $z=\sum_{p\in U_2\cap U_5}w_p$, and put $\lambda=\ln3-13/66>0$. The single-source reciprocal estimate gives $F_i/D_i<\exp(10/9-\lambda E_i)$ for either source. Consequently
$$
 2^{r_5}\ <\ 2\cdot5^{d(e)}\,2^{-(H_5-r_5)}\exp(-\lambda E_5).
$$
From (6), $e<(3d+1)2^{r_5}$, so any pair with $B_5\ge e$ must satisfy
$$
 e<8x(a)5^{x(a)-z}\,2^{-(H_5-r_5)}\exp(-\lambda E_5).
$$
Combining with the binary-source identity gives the necessary inequality
$$
 e <
 8\exp(10/9)(2^a+1)\log_5(2^a+1)\,
 2^{-(H_2+H_5-r_5)}\,5^{-z}\,
 \exp[-\lambda(E_2+E_5)]. \tag{11}
$$
Here $H_5-r_5=\sum_{p\in U_5}(h_p-{\bf1}_{w_p>0})\ge0$. Thus lower bounds for any of the four costs $H_2$, $H_5-r_5$, $z$, $E_2+E_5$ obtained from a partial factorization or a partially expanded closure can only increase the right side of (11). If that upper estimate is already at most $e$, the actual pair has $B_5<e$ without finishing the closures. For a partially counted collision term use only the excess over one among occurrences already certified. These are two separate source excess counts, so a cross-source duplication by itself is not counted as an internal excess. A shared positive charge is measured separately by $z$.

For an integer-only sufficient test put $k=\lfloor\log_5(2^a+1)\rfloor$ and $E=E_2+E_5$. In deriving (11), use $x(a)\le k$ before inserting its power bound. The established comparisons $\exp(10/9)<61/20$ and $\exp(13/66)<5/4$ give
$$
 5e\,2^{H_2+H_5-r_5}\,5^z\,12^E
 \ \ge\ 122k(2^a+1)5^E
 \quad\Longrightarrow\quad B_5<e. \tag{12}
$$
[The verifier](verify_deficit.py) checks (12) against exact supplies on all 1,408 pairs. It certifies 1,020. In the previous 65-pair selection meeting the numerical H2 filters it certifies 61, and in the 60-pair large-$M_2$ subset it certifies 56. Using partial closures, the numbers newly certified at depths 1, 2, 3, 4, 5, 6 are respectively $(6,18,22,13,1,1)$ for the 65 and $(2,17,22,13,1,1)$ for the 60. Depth zero uses only the two source factorizations and the valuations of the known successors; each subsequent depth expands the previous frontier. The other four rows also have $B_5<e$ by direct evaluation. A failed sufficient test gives no opposite inequality.

A second test needs the exact binary-only supply $x(a)$ but does **not** query any $v_5(p+1)$ from the five-source side. From (3) and $F_5/D_5<(61/20)(5/12)^{E_5}$,
$$
 20\cdot5^e\cdot2^{1+H_5}12^{E_5}
 \ \ge\ 61(5^e+1)5^{x(a)+E_5}
 \quad\Longrightarrow\quad d(e)>x(a),\quad B_5<e. \tag{13}
$$
One may use lower bounds for $H_5,E_5$ obtained by expanding any subset of the five-source tree, since every newly found unit of excess improves the ratio by $12/5$. On the same 65 selected pairs, (13) certifies the deficit on **all 65**; the cutoffs first sufficient at depths 0, 1, 2, 3 occur respectively 6, 40, 16 and 3 times. The corresponding counts on the 60 high-$M_2$ rows are 5, 37, 15 and 3. This verifies the previously observed deficits using only parity costs and multiplicities on the five-source side. It leaves open whether arbitrary large H2 pairs must satisfy one of the criteria.
