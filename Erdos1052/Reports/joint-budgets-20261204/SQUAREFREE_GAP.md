# Absolute localization of repeated odd prime bases

Let $N$ be unitary perfect and put
\[
 {\cal R}(N)=\{r\text{ odd prime}:r^2\mid N\},\qquad
 \delta(N)=\sum_{r\in{\cal R}(N)}\frac1r.
\]
If the set of repeated odd bases is nonempty, then
\[
                        \boxed{\delta(N)>10^{-15}.}                 \tag{1}
\]
Thus if there are $k>0$ repeated odd prime bases, the least is less than $10^{15}k$. In particular **a single varying repeated odd base is bounded absolutely**, independently of its exponent, the binary exponent and the number of ordinary prime factors. This reduces that class to finitely many choices of the exceptional prime. Finiteness at a particular fixed exceptional prime, including 5, still needs a separate argument.

The proof certifies a gap in the products of hereditary singleton prime sets. Graham used ascending chains from Mersenne primes in classifying unitary perfect numbers with squarefree odd part. Here the gap lemma admits open, unsupplied vertices and imposes no binary source. [Graham's paper](https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf) · [Earlier variable-prime reduction](../global-budget-20261204/VARIABLE_PRIME.md)

## A gap for singleton products

Call a finite set $P$ of odd primes admissible if every odd prime factor of every $p+1$, $p\in P$, belongs to $P$, and
\[
              \sum_{p\in P} v_q(p+1)\le1\qquad(q\in P).
\]
Define $F(P)=\prod_{p\in P}(1+1/p)$, $T_a=2^{a+1}/(2^a+1)$, and $\epsilon=10^{-12}$. For every admissible $P$,
\[
 F(P)\notin[C-\epsilon,C)
 \quad\text{for }C=2,\ T_1,\ldots,T_{43}.                         \tag{2}
\]
The strict upper endpoint matters, since $T_1,T_2,T_6$ are attained by familiar examples.

The sorted prefixes of $P$ are admissible because every odd factor of $p+1$ is smaller than $p$. At a prefix with accumulated factor $F$, let $A$ be its labels with zero valuation in the product of all already selected numerators $p+1$. The next selected prime must be
\[
                 p=2^h\prod_{q\in B}q-1,\qquad B\subseteq A,\ h\ge1.
\]
Its selection deletes $B$ from $A$ and adds $p$. The empty subset accounts for Mersenne primes. This transition accounts for every admissible set in increasing label order.

Let $T=C-\epsilon$ and suppose $F<T$. We bound the smallest next label $p$ in any completion reaching $T$. At each additional vertex choose one odd child dividing its successor sum, if a child exists. The selected edges form disjoint increasing chains when read from smaller to larger labels: each small prime can be used only once, and an upper label has at most one selected child. Each new chain either continues from one of the $|A|$ open prefix vertices or has a new Mersenne starting vertex $w\ge p$. Along any such chain a successor $v'$ above $v$ is at least $2v-1$. The product along a chain starting at $w$ is bounded by $(w+1)/(w-1)$. Indeed its factors are bounded by those at the minimal labels $v_j=1+2^j(w-1)$, where $v_{j+1}+1=2v_j$ and telescoping gives the stated bound. Its logarithm is at most $2/(w-1)$.

Every continuation from the prefix has first new label at least $p$. Let $h_0$ be the least integer with $2^{h_0}-1\ge p$. Including composite candidates only increases the upper estimate for new Mersenne starting labels:
\[
 \sum_{h\ge h_0}\frac{2}{2^h-2}
 \le \frac4{2^{h_0}-2}\le\frac4{p-1}.
\]
Thus $\log(T/F)\le(2|A|+4)/(p-1)$. Since $\log(T/F)\ge(T-F)/T$,
\[
              p\le1+\frac{T(2|A|+4)}{T-F}.                       \tag{3}
\]
For each visited prefix (3) is evaluated with integer numerator and denominator. The finite subsets and admissible powers of two in the resulting interval are exhaustively scanned. A branch with $F\ge C$ is discarded by monotonicity. A hit in $[T,C)$ stops the program with its actual path. Every traversal terminated without such a hit. Primality screening only rejects composites witnessed by a divisor or a failed strong probable-prime test. Retaining a composite can introduce extra branches and cannot remove a true path. The run at $C=2$ visited 489 nodes, and its largest allowable next-label bound was $569590044888$. All 43 other ceilings and their node counts and largest bounds are in the log. [Exact verifier](verify_squarefree_gap.py) · [Output](SQUAREFREE_GAP_LOG.txt)

## Comparing an unrestricted solution to its singleton prefix

Write $N=2^a\prod p^{e_p}$ with $p$ odd. Exact unitary abundancy implies every odd prime factor of $p^{e_p}+1$ divides $N$, and every singleton prime receives at most one copy among all the numerators.

Suppose $0<\delta\le10^{-15}$ and take $Y=10^{15}$. Every repeated odd base exceeds $Y$, since it is at least $1/\delta$ and $Y$ is composite. The odd primes of $N$ at most $Y$ therefore form an admissible set $P$: the forced odd divisors of $p+1$ are smaller, and no singleton can receive a duplicate. We have $F(P)<T_a$ because at least one complete repeated block was omitted.

On all singleton vertices of $N$, select one **singleton** child dividing $p+1$, if one exists. Unit capacity again gives disjoint chains. Each initial vertex has the form
\[
                 w=2^h d-1,\qquad h\ge1,\qquad
                 d\text{ supported on }{\cal R}(N).
\]
For $d=1$ there are at most 50 Mersenne starting labels at most $Y$ since $Y+1<2^{50}$. On each such chain the portion beyond $Y$ has log cost at most $2/(Y-1)$. All Mersenne chains starting above $Y$ together cost at most $4/(Y-1)$ by the geometric calculation above.

Every other starting label has $d>1$. Its whole chain costs at most $2/(2^h d-2)\le4/(2^h d)$. Unique factorization identifies each possible $w$ with its pair $(h,d)$. Extending the sum to all such pairs bounds these chains' combined log contribution by
\[
          4\left(\prod_{r\in{\cal R}(N)}(1-1/r)^{-1}-1\right)
          \le16\delta.
\]
Indeed $-\log(1-1/r)\le(3/2)/r\le2/r$ for odd $r$, and $e^{2\delta}-1\le4\delta$ for $\delta\le1/4$. Finally the repeated primary factors themselves contribute at most $\sum_r r^{-2}\le\delta$. We conclude that
\[
 L=\log(T_a/F(P))\le \frac{104}{10^{15}-1}+17\delta
     <1.3\cdot10^{-13},\qquad T_a-F(P)\le2L.
\]
For $a\le43$ this contradicts the certified gap below $T_a$. For $a\ge44$, $2-T_a=2/(2^a+1)<1.2\cdot10^{-13}$, and hence $2-F(P)<10^{-12}$, contradicting the gap below two.

The bound permits unboundedly many repeated primes and a fixed repeated base with arbitrarily large exponent. Those cases remain part of the original finiteness problem.
