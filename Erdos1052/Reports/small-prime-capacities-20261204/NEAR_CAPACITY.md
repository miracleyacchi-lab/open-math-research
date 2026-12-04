# How far a search for an overloaded odd prime must go

Write any even integer as $n=2^a\prod p^{t_p}$, put $A(n)=\sigma^*(n)/n$, and set $t_r=0$ outside its support. Count only supplies from odd singleton rows,
$$ C_r=\sum_{p\parallel n,\ p\ {\rm odd\ prime}}v_r(p+1). $$
Let $J$ consist of all odd repeated prime bases and all odd primes with $C_r>t_r$. The latter may lie outside the support. Define $R=\min J$ when it exists. No closure, binary balance, bound on the exponents, or primality hypothesis beyond the definitions is needed in the following statement. An anchor is an odd repeated base or a singleton $p$ for which $(p+1)/2$ is not an odd prime, regardless of whether that half-shift divides $n$.

**Theorem.** Suppose $0<2-A(n)\le10^{-13}$. Then $J$ is nonempty. As $R\to\infty$, for each fixed $B\ge0$ there are constants $c_B,C_B>0$ with
$$
 \sum_{r\in J:\ b(r)>r^B}\frac1r\ge C_B\log R,
 \qquad \#\{r\in J:b(r)>r^B\}\ge\exp(R^{c_B}).
$$
Here $b(r)$ counts distinct odd singleton primes $p\mid n$ such that $r\mid p+1$ and every odd prime dividing $p+1$ belongs to $J$. The same result holds for $A(n)=2$ if there is at least one repeated odd base, as in the earlier exact theorem. In particular **if the odd part is squarefree and the strict near-equality holds, there exists an odd prime $r\ll (\log(2+m))^C$ with $C_r>t_r$**, where $m$ is the anchor count and $C$ and the implied constant are absolute. Thus a cutoff growing only polylogarithmically with $m$ detects an actual surplus from singleton rows in this class.

**Proof.** For $J$ empty, the set $P$ of all odd prime divisors is singleton, closed under odd divisors of $p+1$, and no odd prime is supplied more than once. Put $F(P)=\prod_{p\in P}(1+1/p)$ and $T_a=2/(1+2^{-a})$. Then $0<T_a-F(P)\le10^{-13}$. The [certified hereditary singleton gap](../joint-budgets-20261204/SQUAREFREE_GAP.md) excludes this for $a\le43$ at $T_a$ and for $a\ge44$ at 2. Hence $J$ is nonempty.

Assume now $R$ is large. With $Y=\lfloor R/2\rfloor$, the primes of $n$ at most $Y$, apart from 2, form an admissible hereditary singleton set $P_Y$. Indeed an odd divisor of a small singleton successor is smaller than the singleton, must be present because its $C_r$ is positive, and receives at most one copy. We have $F(P_Y)<T_a$. For strict deficiency this follows from $F(P_Y)\le A(n)/(1+2^{-a})$. At exact abundance with a repeated base some factor has been omitted. The same gap certificate yields
$$T_a-F(P_Y)\ge 10^{-12}-2^{-42}.$$
The full odd product exceeds $F(P_Y)$ by at least $10^{-12}-2^{-42}-10^{-13}$. Its logarithmic excess over this prefix is at least half that much, since the odd product is at most 2.

For each singleton choose one odd child outside $J$ dividing its successor if there is such a child. That child is a singleton of $n$, has at most one incoming occurrence, and is smaller than the parent. The choices therefore partition all singleton primes into paths. At their bottoms all odd successor factors belong to $J$. Repeated primary blocks cost $O(1/R)$ in total log abundance by $\sum_{j\ge R}j^{-2}$. Paths starting at a Mersenne prime at most $Y$ contribute $O((\log Y)/Y)$ beyond the prefix, and all Mersenne paths starting above $Y$ together cost $O(1/Y)$. For these bounds the chain beginning at $w$ has product at most $(w+1)/(w-1)$, by the lower bounds $1+2^i(w-1)$ on its successive labels. Consequently paths starting at non-Mersenne bottoms still carry a fixed positive log mass, independent of $n$ and $R$ once $R$ is large.

Write a bottom as $p=2^h d-1$ with $h\ge1$, $d>1$ odd and every prime factor of $d$ in $J$. Its whole path costs at most $4/(2^h d)$. At this point only the following facts enter the [already proved largest-factor sieve](../joint-budgets-20261204/REPEATED_MASS.md): these labels are distinct primes, their total path mass is bounded below, and the support restriction on $d$ holds. For clarity, set $\alpha=1/(B+3)$. Discard labels with any nonheavy divisor $r\mid d$, $r\le d^\alpha$; their total cost is at most $4\sum_{r\ge R}r^{-3}$. Group the rest by $X\le P^+(d)<2X$, with $X=2^jR$. The two-prime sieve for $s=P^+(d)$ and $p=2^h(d/s)s-1$ bounds the mass on this interval by
$$ \ll_B \frac{\min(\exp H(2X),\ \log(2X)/\log R)}{(\log X)^2},\quad
 H(T)=\sum_{r\le T,\ r\in J,\ b(r)>r^B}1/r. $$
The previous proof of this estimate permits every set of allowed primes. It does not require those primes to divide the original integer. Summation gives total mass $O_B((1+H(\infty))/\log R)$, proving the harmonic lower bound. Mertens' estimate then puts at least one unit of harmonic mass beyond $\exp(R^{c_B})$ for sufficiently small $c_B>0$. This yields the stated cardinality.

Take $B=1$ and a heavy $r>\exp(R^{c_1})$. Of the $b(r)>r$ distinct supplying leaves, at most one can have $(p+1)/2$ an odd prime: that prime would have to equal $r$ and $p=2r-1$. All other leaves are anchors, so $m\ge r$. This bounds $R$ by a fixed power of $\log(2+m)$, adjusting constants for bounded $R$. When the odd part is squarefree, every member of $J$ represents an actual singleton-row overload. For general odd parts, including H2 at $R=5$, the dichotomy between a small repeated base and an actual overload is essential. No uniform upper bound for $m$ follows.

The quantitative sieve and its hereditary gap input are paper proofs with the latter's finite part independently replayable. The controls in [the accompanying verifier](verify_near_capacity.py) check singleton-only target conventions on the five exact examples and on strictly deficient squarefree-odd approximants. They do not estimate the implicit asymptotic constants.

The three certified squarefree-odd examples with exact binary and odd budgets through 31 have $(m,a,R)=(26,54,41),(32,66,41),(50,102,37)$. Their absolute deficiencies are all strictly between $4.9\cdot10^{-14}$ and $5.0\cdot10^{-14}$. Here $R$ counts only singleton-row arrivals. [Exact source factorizations](squarefree_near_witnesses.json) · [Replay](NEAR_CAPACITY_LOG.txt).
