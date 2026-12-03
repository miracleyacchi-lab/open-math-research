# Reconstructing singleton anchor paths from the terminal primes that remain unsupplied

Suppose that $5^e$, $e\ge2$, is the only repeated odd primary block of a unitary perfect number $N$. An odd base $p$ is called an anchor if its exponent exceeds one or $(p+1)/2$ is not an odd prime. Among such numbers with at most thirteen anchors, the only example is Wall's
$$
146361946186458562560000=2^{18}3\,5^4\,7\,11\,13\,19\,37\,79\,109\,157\,313 .
$$
The [low-exponent completion](LOW_EXPONENTS.md) eliminates $2\le e\le40$ beyond the example under the same thirteen-anchor bound. As an independent check, the entire forced path is $(7,13)$ for $e=2$ or $(79,157,313)$ for $e=4$. The other exponents in that interval have repeated ordinary supply. Install each required path before choosing any further roots, and remove all its labels from the available tips: the upper endpoint is already supplied by $5^e+1$ and each earlier label by its regular successor. The two fixed roots consume no other ordinary tips. This leaves the initial available tip set $\{3\}$, and allows later roots below 79. The [fixed-path verifier](verify_fixed_five_paths.py) uses a separate bisection, direct binary five-valuation and recursive prime certificates for the collision test. All eligible counts at twelve and thirteen anchors agree with the first verifier. [Independent log](FIXED_FIVE_PATHS_LOG.txt).

For $e\ge41$ the search excludes all numbers in this class with at most thirteen anchors. It applies to either parity of $e$ and does not require the extra congruence restrictions on the exponents in H2.

## Exact generation of possible roots

As proved in the [anchor decomposition](../global-budget-20261204/ANCHORS.md), each anchor $b$ starts a path of successive regular singleton primes
$$ b,\quad 2b-1,\quad \ldots,\quad u=1+2^l(b-1). $$
Here $l$ can be zero. These paths are disjoint and partition the odd prime bases. For the anchor counts under consideration, [the missing-prime theorem](MISSING_PRIMES.md) forces 3 to occur; its exponent is one under our hypothesis. The 3-path is isolated because its possible successor 5 is itself a repeated anchor. The 5-path is likewise isolated because its possible successor is 9. All other roots and all their extensions have exponent one. By the published classification at $a=v_2(N)\le10$, every possible solution in this class has $a\ge11$. [Subbarao, Cook, Newberry and Weber, Theorems 1–2](https://www.math.ualberta.ca/~subbarao/documents/Subbarao_Cook_Newberry_Weber1972.pdf#page=3).

Order the remaining roots by their bases $b$. Suppose all paths starting at smaller roots have been chosen, including their lengths. Call the greatest prime of each path its tip. The tips not yet supplied by an ordinary anchor are stored in a set; initialize that set to $\{3\}$. The factor $5^e+1$ is left unexpanded, so the inclusion of 3 even when $e$ is odd can allow extra branches.

Every ordinary prime divisor $z$ of $b+1$ is strictly less than $b$. It belongs to a previously chosen path, since its own root is at most $z$. The supply equality $\sigma^*(N)=2N$ allows exactly one occurrence of $z$ in all source integers combined. If $z$ is not a tip, then its own regular successor has already supplied it. Thus
$$
 b+1=2^h5^w J,\qquad h\ge1,\quad w\ge0,\quad
 J=\prod_{z\in S}z
$$
for a subset $S$ of currently available tips. A candidate with $h=1$ and $w+|S|=1$ has odd prime predecessor and is a nonanchor. Try all remaining candidates $b$, in increasing-root order. For each allowed prefix of its forward path, delete $S$ from the available tips and append the new tip $u$. Reject repeated labels. Each nonterminal vertex of the new path is supplied by its own regular successor. Conversely these tests retain every actual choice. They can retain configurations that still need a supplied tip from $2^a+1$ or $5^e+1$.

This rule uses all ordinary children of an actual singleton anchor. Its list of possible factors $J$ has at most $2^k$ entries with $k$ previously opened paths. It applies more generally with a fixed set of exceptional repeated primes by replacing $5^w$ with their allowed prime powers, provided the repeated paths and any omitted suppliers are accounted for.

## A finite root interval that respects both discrete exponents

Write $C$ for the abundance of every fixed singleton path, omitting the $5^e$ factor. Start with $C=4/3$. An ordinary singleton path $(b,\ldots,u)$ multiplies $C$ by $2^l(b+1)/u<(b+1)/(b-1)$. Track
$$ H=2+\sum(h+l),\qquad W=\sum w, $$
summing over the chosen roots. Every regular extension contributes one dyadic unit and zero powers of 5. Thus for a complete configuration $a=H$, since $v_2(5^e+1)=1$, and
$$
 e=W+v_5(2^a+1),\qquad
 v_5(2^a+1)=
 \begin{cases}1+v_5(a),&a\equiv2\pmod4,\\0,&\text{otherwise}.\end{cases}
$$
The last valuation follows from $2^2=-1\pmod5$ and the odd-exponent lifting formula at 5.

At a partial configuration with $r>0$ roots remaining, put $T_a=2^{a+1}/(2^a+1)$ and let $E$ be the chosen lower bound on $e$. In a true completion $C(1+5^{-e})<T_a<2$. If $C\ge2$ the branch dies. Otherwise take the least $e_0\ge E$ with $C(1+5^{-e_0})<2$. For each $a\ge\max(11,H+r)$ with $T_a>C$, find the least $e_a\ge e_0$ with $C(1+5^{-e_a})<T_a$. Define
$$ \rho=\min_a\frac{T_a}{C(1+5^{-e_a})}>1 . $$
To compute the minimum, stop after the first $a$ with $e_a=e_0$: all later terms have the same denominator and increasing numerator. Existence follows from $T_a\uparrow2$. The strict inequality in the definition handles exact coincidences of a partial abundance with $T_a$.

Since the remaining root bases are at least the smallest one $b$, it follows that $((b+1)/(b-1))^r>\rho$. Integer bisection gives the largest allowable $b$. The starting upper endpoint $2+\lfloor2r\rho/(\rho-1)\rfloor$ suffices by $(1-x)^r\ge1-rx$ at $x=2/(b+1)$. Enumerate all $h,w,S$ in this finite interval rather than testing all integers up to the endpoint. For one remaining root, if $b\le B$, its true path length is strictly less than $b-1$ by Fermat's little theorem. Therefore $a\le H+\operatorname{bitlength}(B+1)+B$. Its remaining $w$ must be at least $E-W-1-\lfloor\log_5(H+\operatorname{bitlength}(B+1)+B)\rfloor$. This optional last-step bound can be disabled.

At a complete configuration compute $a,e$ from the exact integer valuations above and test the identity $C(1+5^{-e})=T_a$ by rational arithmetic. For true prime labels this is just the unitary perfect equation, even if some earlier supply tests were relaxed. The program rejects composites only by small divisors or Miller–Rabin witnesses. Any composite passing these tests enlarges the list. The sole returning example has the displayed elementary prime factorization and can also be checked directly.

## Exact anchor cost of both source factorizations at every rank

The tip argument also gives a formula for any number in the stated class, including ranks outside the search; it does not require the presence of 3. Let $m$ count all anchors, let $R_2$ and $R_5$ count the distinct ordinary primes in $2^a+1$ and $5^e+1$, and let $J_b$ be the part of $b+1$ coprime to 10 for each ordinary singleton anchor $b$. Then
$$
  m-1=R_2+R_5+\sum_{b\ \mathrm{ordinary\ anchor}}\omega(J_b).       \tag{1}
$$
The 5-path is isolated, so there are exactly $m-1$ ordinary tips. Every tip must be supplied once, either from a source or from an ordinary anchor successor. Conversely any ordinary prime furnished that way is necessarily a tip because each ordinary nontip already receives its unique factor from its next regular vertex. All $J_b$ are squarefree in an actual solution. In particular (1) charges at least two additional anchors for each ordinary anchor with $v_2(b+1)=1$ and $v_5(b+1)=0$: its $J_b$ cannot be 1 or a prime by the definition of an anchor. On Wall's number the three contributions on the right are $3,1,2$, recovering its seven anchors.

In fact every unitary perfect number has an exact version. Let $S$ consist of 2 and every repeated odd base, let $i$ count the repeated anchors whose path has no regular successor, and let $\Omega_{S'}(n)$ count prime factor occurrences outside $S$. Then
$$
 m=i+\Omega_{S'}(2^a+1)
       +\sum_{b\ \mathrm{odd\ anchor}}\Omega_{S'}(b^{v_b(N)}+1).
$$
Every path other than an isolated repeated anchor ends in one singleton tip. Every other singleton is already supplied by its regular successor. The only possible remaining suppliers are exactly the binary source and the anchor blocks, so the singleton valuation equations give the identity with no restriction on the repeated set. It bounds anchor count from below whenever one or more blocks need many different singleton primes in their successors. The [five known controls](verify_tip_identity.py) check the identity from their actual prime-power factorizations. For Wall the unrestricted right-hand contributions are $1,3,3$, since the last term also includes the repeated 5-source.

Write $a=2^u s$ and $e=2^w v$ with $s,v$ odd. For each $d\mid v$, the exponent $2^{w+1}d$ yields a distinct primitive prime of $5^{2^{w+1}d}-1$ dividing $5^e+1$. For base 5 there is no exception here, including at order 2, when the prime is 3. For each $d\mid s$ the analogous construction with 2 and order $2^{u+1}d$ gives an ordinary prime dividing $2^a+1$, except that order 6 has no primitive prime and the order 4 prime is 5. Across the two sources the ordinary primes are distinct by exact supply. Thus (1) yields
$$
 m\ge 1+\tau(s)+\tau(v)-\mathbf1_{u=1}-\mathbf1_{u=0,\,3\mid s}
                 +\sum_{b\ \mathrm{ordinary\ anchor}}\omega(J_b).    \tag{2}
$$
In particular for odd-$e$ H2, where $a=2s$ and $s$ is odd, $m\ge\tau(s)+\tau(e)+\sum_b\omega(J_b)$. Interchanging many distinct prime exponent factors for a fixed small number of anchors is impossible. [Zsigmondy's primitive divisor theorem and its exact exceptions](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/0998-3.pdf#page=2).

For unrestricted unitary perfect numbers, let $\rho$ count the repeated odd bases and $n_b$ denote the odd part of $t_b=v_b(N)$ for each such base. Write $[x]_+=\max(0,x)$ and set $\varepsilon_2=\mathbf1_{u=0,\,3\mid s}$, $\varepsilon_b=\mathbf1_{t_b\ \mathrm{odd},\ b+1\text{ a power of }2}$. The unrestricted identity and the same primitive-divisor theorem give
$$
 m-i\ \ge\ [\tau(s)-\rho-\varepsilon_2]_+
   +\sum_{b\ \mathrm{repeated}}[\tau(n_b)-(\rho-1)-\varepsilon_b]_+.
$$
Indeed each repeated base $b$ has distinct required primitive orders $2^{v_2(t_b)+1}d$, $d\mid n_b$. Only the order-two Mersenne exception applies to an odd base. Of these required primes at most $\rho-1$ are other repeated bases, since a fixed prime has only one order for $b$, and $b$ itself never divides its successor block. For the binary source at most $\rho$ guaranteed primes are repeated. The remaining occurrences belong to distinct singleton tips by the exact identity. In particular every unrestricted solution obeys $\tau(s)\le2m+1$ and $\tau(n_b)\le2m$ for each repeated odd base, even if its odd primary powers have unbounded multiplicities.

Under the odd-$e$ H2 hypotheses of the all-divisor theorem, for a fixed prime $b>5$ dividing $e$, the same count also transfers the all-divisor order estimate to anchors: if $b^k\mid e$ and $\log K_{b^k}\le k^A$ with fixed $A$, the [summed order inequality](GRANDCHILDREN.md) gives $\sum_{j=1}^k I_{b^j}\ge(\tfrac12\log b-o(1))k^2/\log k$. The roots counted by these $I_{b^j}$ are distinct five-source primes, so the entire sum is at most $R_5\le m-1$. The conclusion is conditional on the child products in those layers. Formulae (1) and (2) have no upper-budget assumption.

## Verification

[verify_ordered_tips.py](verify_ordered_tips.py) accepts the first and last anchor counts, an optional exponent floor and the switch `--all-leaves` to visit last roots that already fail the five-charge bound. Use `python verify_ordered_tips.py 2 11 --emin 2` and `python verify_ordered_tips.py 2 13`. At $E=2,m=10$ the main search completes 346,291 configurations, of which 346,080 pass the exponent floors, and none gives equality. Wall's number occurs once at $m=7$. At $E=2,m=11$, the 3,372,637 completed configurations include 3,372,334 meeting the two exponent floors and none gives equality. At $E=41,m=12$ the unrestricted last step gives 1,441,820 complete configurations, only two with the required five-exponent and neither exact. The pruned search tests 1,356 completions at this $m$ and retains the same two. At $E=41,m=13$ there are 6,015,326 recursion nodes and 98,226 complete configurations after pruning. Exactly 735 meet the two exponent floors; all fail the abundance equality. Separate implementations use a wider root interval, a different order of enumeration and independent primality/valuation procedures; the raw counts need not agree for different supersets. [Primary run log](ORDERED_TIPS_LOG.txt).

The classification is a finite exact-arithmetic proof. It does not bound the number of anchors in all H2 solutions or settle finiteness. The complete enumeration has not been formalized in Lean.

The [fixed-exponent extension](LOW_EXPONENTS.md) now covers all the remaining $2\le e\le40$ through thirteen anchors as well. Combined with the high-exponent search, Wall's number is the only solution in the entire repeated-five class through thirteen anchors.
