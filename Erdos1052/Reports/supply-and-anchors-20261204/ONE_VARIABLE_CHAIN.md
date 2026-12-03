# One arbitrary divisor chain and bounded-period companion chains

**Theorem.** Fix nonnegative integers $k,d$ and a positive integer $h$, and a rational number $R>1$. Consider all positive integers $N$ of unitary abundancy $\sigma^*(N)/N=R$ whose odd prime support can be partitioned into at most $k$ companion chains and at most one distinguished chain. Here a chain is a list of distinct increasing odd primes $p_0,\ldots,p_l$ with $p_i+1=m_i p_{i-1}$ and integer $m_i\ge2$. On each companion chain the finite word $m_1,\ldots,m_l$ is a prefix of a periodic word of period at most $h$. Both the word and its entries can vary with the chain and the number. Every prime exponent on every companion chain is arbitrary. The distinguished chain has arbitrary multipliers, with arbitrary prime divisors, and at most $d$ noninitial vertices of exponent greater than one. Its initial exponent is arbitrary. The resulting set of integers is finite and effectively enumerable. In particular this holds for $R=2$. It also holds simultaneously for all integral targets $R\ge2$, even if $R$ is allowed to vary.

The partition refers to the prime labels. An edge from an upper vertex of even exponent is permitted by this geometric definition. It need not supply its predecessor in the unitary divisor sum. The theorem concerns this geometric partition and requires no implied supply identity at such vertices.

For $h=1$ this allows any constant multiplier on each companion, including a different constant on each chain. In particular one may remove one arbitrary singleton chain, then cover the remaining support by a bounded number of the usual multiplier-two runs. The number of anchors *inside* the removed chain can grow with its length. The proof does not give a uniform covering of all solutions by these classes. The [earlier smooth-chain application](../../Research/undated/general-ray-research/erdos1052_general_ray_proof.md) proves finiteness with a fixed bound on the number of off-chain primes in the special five-source equation. The [subsequent unrestricted prime-chain theorem](../../Research/2026-12-01/resume/task3/SMOOTH_PRIME_RAY_IRRATIONALITY.md) proves irrationality with any multiplier sequence. The present deduction allows unbounded companion lengths, arbitrary exponents on those companions and a bounded count of repeated noninitial blocks on the distinguished chain, at every fixed rational target.

## Three facts about ascending chains

1. The full singleton-factor product of a chain starting at $s$ is at most $(s+1)/(s-1)$. Indeed, with $M_0=1$ and $M_i=m_1\cdots m_i$, one has
   $$
   \frac{p_i}{M_i}=s-\sum_{j=1}^i\frac1{M_j},\qquad
   \prod_{j=0}^i(1+1/p_j)=\frac{s+1}{p_i/M_i}.
   $$
   The sum of reciprocals is less than one. The same upper estimate holds with arbitrary positive exponents, since each factor only decreases. Truncating each of $k+1$ chains at a label cutoff $B>1$ omits a combined factor at most $((B+1)/(B-1))^{k+1}$.

2. An infinite chain of primes cannot have periodic multipliers. Let $L$ be a period, choose a vertex prime $p_j$ larger than every entry, and write the full-period transition as $x\mapsto Mx-c$. Its reduction modulo $p_j$ is a permutation because $M$ is a unit. Iterating from $p_j\equiv0$ gives a later vertex strictly larger than $p_j$ and divisible by it.

3. For every infinite chain of primes, its full singleton-factor product is irrational, with arbitrary multipliers. Indeed a hypothetical rational $C/D=\lim p_i/M_i$ would give integers $1\le r_i=Dp_i-CM_i\le D$. The recurrence $m_{i+1}r_i=r_{i+1}+D$ forces every $m_{i+1}\le2D$. This supplies a finite multiplier alphabet. Removing inactive primes and normalizing the remaining states then makes the predecessor unique and the recurring multiplier word periodic, contradicting fact 2. See [the unrestricted prime-ray theorem, Sections 1–3](../../Research/2026-12-01/resume/task3/SMOOTH_PRIME_RAY_IRRATIONALITY.md), its [independent audit](../../Research/2026-12-01/resume/task1/RAY_IRRATIONALITY_INDEPENDENT_AUDIT.md), and the [archived Lean statement](../../Lean/legacy/20261201/lean_new/PrimeRayIrrationalLimit.lean). The finite multiplier alphabet is a consequence of rationality, not a hypothesis on the original numbers.

## Proof of finiteness

Write $a=v_2(N)$, allowing $a=0$. For a fixed $a$, the equation $\sigma^*(N)=RN$ bounds the number of odd bases by $a+v_2(R)$, because every odd primary block contributes an even sum and the binary block, if present, contributes an odd sum. There are then finitely many possible odd primary powers. Fix their count and sort them increasingly. If a proper prefix, with the binary block included when present, has abundancy $P<R$ and $j$ positions remain, the next primary power $u$ must satisfy $P(1+1/u)^j\ge R$. This bounds $u$ at each step. Thus an infinite sequence of distinct solutions has a subsequence with $a\to\infty$.

Pad the tuple with empty chains. By successive extraction on each finite interval of prime labels, fix all chain memberships and orders of the persistent labels. For each such label choose a subsequence on which its exponent is fixed or tends to infinity. The latter contributes one to the limit. Fact 1 gives a uniform estimate on the omitted tails, so the product of the limiting factors equals $R$. Passing to a subsequence also fixes the chosen periods of all companion chains. If an infinite companion chain persisted, then every finite part of its fixed multiplier word would have that period. Fact 2 excludes this. Hence the persistent companion labels form a finite set $H$.

If the distinguished chain also had finitely many persistent vertices, its limiting product together with the companions would be exactly $R$ and consist of finitely many fixed factors. Indeed every divergent exponent contributes one. All of the fixed factors occur **identically** in sufficiently late numbers. The additional binary factor $1+2^{-a}>1$ and all other factors at least one would force actual abundancy strictly greater than $R$, a contradiction.

Therefore the distinguished chain has an infinite persistent sequence of primes. At most $d$ of its noninitial fixed labels can remain repeated, since any finite collection of the repetitions occurs simultaneously in sufficiently late original numbers. Discard a finite prefix through the last persistent repeated vertex and the root. The limit from the discarded prefix and the finite companion set $H$ is a positive rational. Every vertex of the remaining infinite distinguished tail has singleton exponent. Its product must then be rational, as their combined product is the rational number $R$. This contradicts fact 3.

If the target can be any integer $K\ge2$, each of at most $k+1$ chain factors is at most two by fact 1, and the binary factor is at most $3/2$. Hence $K\le3\cdot2^k$. The finitely many fixed-target conclusions cover all these integers.

## Effective search

An explicit terminating search for a binary exponent bound is available, even though the proof gives no small bound for general $k,h,d$. For a cutoff $B=2^j\ge4$, enumerate disjoint tuples of chain prefixes with odd prime labels at most $B$. Test the companion period condition, the distinguished-chain divisibility conditions, and the following finite choices for each prime $p$. Either specify its exponent $t$ with $p^t\le B$, or use a symbol for $p^t>B$, which necessarily represents a repeated block when $p\le B$. Impose the limit of $d$ noninitial repeated blocks on the distinguished prefix.

Let $P$ be the product of the specified odd factors only. Let $U$ be the count of unspecified factors in this tuple. For a number with $2^a>B$ furnishing this tuple, it is necessary that
$$
P<R\le P(1+1/B)^{U+1}\left(\frac{B+1}{B-1}\right)^{k+1}.
$$
For the termination proof across *relaxed* tuples, the error on the right tends uniformly to one. Indeed a chain of odd primes satisfies $p_i-1\ge2^i(p_0-1)$, so $U\le(k+1)(1+\log_2 B)$.

If arbitrarily large dyadic cutoffs retain any tuple, extract a diagonal sequence of such tuples. For each fixed vertex, finite specified exponents stabilize after extraction, or the primary power eventually exceeds every fixed bound and the factor tends to one. The same holds if unspecified and large specified exponents alternate. The interval test, the uniform truncation estimate in fact 1, and the preceding error bound give limiting product $R$. In the finite-core case the finitely many fixed factors eventually all occur in $P$, contradicting $P<R$. In the infinite distinguished-chain case fact 3 supplies the same irrationality contradiction. Thus the argument also excludes such a relaxed sequence. No conditions on the prime divisors of the observed multipliers are needed. Doubling $B$ until there are no surviving tuples terminates. An integer of unitary abundancy $R$ in the specified class must have $2^a\le B$ at that cutoff. The finite primary-power recursion in the first paragraph of the proof now enumerates all such numbers.

## Explicit classification when all odd bases fit in one chain

The only unitary perfect numbers whose **entire odd support** is one ascending divisor chain are $6,60,90$. Here *every* exponent may be arbitrary and no bound $d$ is assumed. A number with no odd bases is not unitary perfect. An odd number cannot be unitary perfect: if its $s$ odd blocks had abundancy 2, then $s\le v_2(2)=1$ whereas one factor is at most $4/3$.

For an even solution, let $s$ be the first chain prime. If $s\ge5$, fact 1 gives odd abundancy strictly below $3/2$. For $a\ge2$ the required odd abundancy is at least $8/5$; for $a=1$ the binary sum 3 requires $3\mid N$. Thus $s=3$. Every multiplier is even. If the first multiplier is at least four, $S=\sum_{j=1}^l M_j^{-1}<1/2$. If it is two, the next prime is 5, whose successor cannot have multiplier two since 9 is composite; hence $S<1/2+1/4=3/4$. The empty chain of extensions has $S=0$. The maximal odd abundancy, computed with singleton exponents, is $4/(3-S)<16/9$. Since $2/(1+2^{-3})=16/9$, the binary exponent is 1 or 2.

* At $a=1$ the dyadic budget is two. An odd exponent at 3 consumes both units, and then $1+3^{-t}=4/3$ gives $t=1$. An even exponent at 3 leaves room for at most one other odd block. Its abundance factor is at most $6/5$, giving an odd product at most $(10/9)(6/5)=4/3$. Equality forces $3^2$ and $5^1$.
* At $a=2$ the binary sum 5 forces the label 5. If the exponent at 3 were even, replacing the singleton factor $4/3$ in the chain envelope by at most $10/9$ would bound odd abundancy by $(16/9)(10/9)/(4/3)=40/27<8/5$. Thus the exponent at 3 is odd. Together the odd blocks at 3 and 5 consume the full dyadic budget three, and $(1+3^{-t})(1+5^{-u})\le8/5$ forces both exponents to equal one.

The resulting $2\cdot3$, $2\cdot3^2\cdot5$, and $2^2\cdot3\cdot5$ all satisfy the defining equality. In particular, any further unitary perfect number needs at least two ascending divisor chains to cover its odd support, regardless of the multipliers or exponents. This list in fact covers all integer unitary abundancies greater than one for a single chain. Fact 1 gives odd abundancy strictly below two, and multiplication by the binary factor of at most $3/2$ still gives total abundancy strictly below three.

## Checks on familiar examples

The theorem only excludes infinite sequences under a fixed set of complexity bounds. The five known numbers themselves have finite chain partitions. The sorted odd bases of 87360 and of Wall’s number both contain consecutive labels 5, 7. Since $5$ does not divide $7+1$, neither number fits the single-chain hypothesis. For example, Wall's number has the seven usual multiplier-two runs recorded in the [network certificate](NETWORKS.md), with exponent four at 5. Taking any of these as the distinguished chain leaves six constant-multiplier companions and needs no repeated noninitial vertex. The case of an arbitrary exponent at an isolated root, and the possibility that a repeated even vertex supplies no copy of its geometric predecessor, are both allowed.

Wall's number also has a cover with exactly **four** unrestricted chains:
$$
(3,5^4,19,37),\quad (7,13),\quad (11,109),\quad (79,157,313).
$$
The superscript only records the primary exponent. The first chain has multipliers $2,4,2$ and one repeated noninitial block. The other three have constant multipliers $2,10,2$, respectively. This fits $(k,h,d)=(3,1,1)$. Four is minimal for its support. Both 3 and 7 have no predecessor, 5 and 11 have 3 as their only possible predecessor, and 19 and 79 have 5 as their only possible predecessor within the support. Each pair forces an additional start distinct from 3 and 7.

[OneChainCap.lean](OneChainCap.lean) verifies the $16/9$ cap in integer arithmetic. For a finite chain rooted at 3 with multiplier product $M$ and final prime $p$, the endpoints $(3,1)$ and $(5,2)$ are exceptional. At every later state $4p-9M\ge4$, since the next value of this difference is $m(4p-9M)-4$. The index never passes through the composite label 9. Lean proves $9M<4p$ and, from the cleared abundancy inequality $2^{a+1}p\le(2^a+1)4M$, derives $a\le2$. The low-exponent enumeration is supplied above.
