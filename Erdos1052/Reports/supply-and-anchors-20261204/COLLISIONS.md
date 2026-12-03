# Many simultaneous suppliers and the weighted deficit

For positive $a,e$ put $x=2^a+1,\ y=5^e+1$. Starting with all ordinary prime divisors of $xy$, expand each distinct ordinary prime $p$ once by adjoining the ordinary factors of $p+1$. Ordinary means prime and different from 2 and 5. Write $U$ for the result, $T=xy\prod_{p\in U}(p+1)$, $B_b=v_b(T)$, and
$$
 c_r=v_r(T),\quad E=\sum_{r\in U}(c_r-1),\quad D=\prod_{r\in U}r^{c_r-1},\quad
 F(U)=\prod_{r\in U}(1+1/r),\quad c(a,e)=\frac{(1+2^{-a})(1+5^{-e})}{2}.
$$
The exact normalization is
$$
 2^{a+1-B_2}5^{e-B_5}=\frac{D}{c(a,e)F(U)}.
 \tag{1}
$$
These expressions are defined even if the candidate fails actual unitary perfection, and even if $x,y,p+1$ have repeated prime factors. They can be read for all growth regimes of the ordinary labels.

## Distinct suppliers, repeated occurrences, and independence from expansion order

Each reachable ordinary child $q$ of $p$ satisfies $q\le(p+1)/2<p$. The closure $U$ is the set of vertices reachable from the two sources by finite directed paths. Any procedure that expands each discovered label once and stops only on exhausting the pending labels computes exactly $U$. Indeed no step can introduce an unreachable label. Induction on path length shows that every reachable label must be expanded. Finiteness follows since every label is bounded by $\max(x,y)$; each expansion removes an unexpanded label from this finite universe. Schedules may differ on the first time an overshoot or collision is detected. The final supplies are the valuations of the same product $T$.

For a fixed ordinary $r$, label the two source occurrences separately even if their underlying integers were equal. Let $\mathcal S_r$ comprise those of the two sources and the distinct ordinary parents $p$ whose factors supply $r$, and let $m_{i,r}\ge1$ be the valuation contributed by supplier $i$. Then
$$
 c_r-1=(|\mathcal S_r|-1)+\sum_{i\in\mathcal S_r}(m_{i,r}-1).
 \tag{2}
$$
This gives an order-free obstruction as soon as three distinct suppliers hit $r$: their *joint* contribution to $D$ at $r$ is at least $r^2$. Four suppliers cost at least $r^3$, and each extra power at any one supplier multiplies that cost by another $r$. Contributions multiply across different target primes. Reaching a common upstream parent along multiple paths does not re-expand its factor $p+1$. For the unrestricted problem with $r^t\parallel N$, the identity takes the form $\sum_i v_r(p_i^{e_i}+1)=t$ for distinct primary blocks, so three suppliers can be consistent if $t\ge3$. Strict descent of ordinary singleton labels was used for the fixed-source closure, not for these unrestricted valuations.

## A stronger bound using a maximum matching

Write $I$ for the set of ordinary vertices having an ordinary child. Form a finite bipartite graph with $I$ on the left, $U$ on the right and an edge $p\sim r$ when $r\mid p+1$. Let $\nu$ be the maximum size of a matching, and put $K=|I|-\nu$. Only distinct parents enter this graph. Counting supplies in (1)–(2) always uses their full multiplicities. We prove
$$
 \boxed{\ F(U)<\frac{11}{4}\prod_{j=1}^K\frac{\pi_j+1}{\pi_j-1}
        \ \le\ \frac{11}{4}\,(1+K/8),\qquad K\le E,\ }
 \tag{3}
$$
where $\pi_j$ is the $j$-th prime at least 17. Empty products are one. Consequently
$$
 (a+1-B_2)\log2+(e-B_5)\log5
 >
 \log D-\log\!\left(\frac{11}{4}c(a,e)\right)-\log(1+K/8).
 \tag{4}
$$
The full product in (3) gives an even smaller loss of at most $2\log\log(K+3)+O(1)$ in (4). Indeed its logarithm equals $2\sum_{j\le K}1/\pi_j+O(1)$; Mertens' theorem gives $2\log\log\pi_K+O(1)$, and $\pi_K=O(K\log(K+2))$. The explicit linear bound on $F(U)$ in (3) requires neither prime estimate. Compare the [previous bound exponential in $E$](../global-budget-20261204/PSEUDOFOREST_BALANCE.md). The conclusion still gives no unconditional upper bound on $E$, $a$ or $e$.

**Choice of edges.** Take a maximum matching. Every unmatched nonleaf has a neighbor and all its neighbors are matched on the right, otherwise its edge to an unmatched right vertex would enlarge the matching. Assign each matched parent its matched child and each remaining parent any eligible child. There are exactly $\nu$ distinct designated children. Among parents designating the same child retain the edge from the *smallest* parent and cut all the others. This leaves at most one incoming and at most one outgoing edge per vertex. There are $K$ cuts and no cycle by strict descent. The retained graph partitions $U$ into ascending paths whose respective initial vertices are all original leaves and the $K$ cut parents. For any system with one assignment per nonleaf, the number of distinct assigned children is at most $\nu$: retaining one representative parent for each is itself a matching. Thus $K$ minimizes the number of extra path starts. Also
$$
 K=\sum_{r\in U}(\#\{\text{parents designating }r\}-1)_+\le E
$$
by (2), without assuming two-parent or simple-valuation behavior.

**Cost of a path.** If it begins at $z$, its increasing labels satisfy $p_i\ge1+2^i(z-1)$ for $i\ge0$. Hence its abundance is bounded by the infinite telescoping product
$$
 \prod_{i\ge0}\left(1+\frac1{1+2^i(z-1)}\right)=\frac{z+1}{z-1}.
$$
If $z=3$ the first possible *ordinary* parent is 11 since 5 is excluded. Including also the case that there is no parent, the sharper bound for this path is $(4/3)(12/10)=8/5$.

**All leaves together.** Every leaf equals $2^h5^w-1$ for $h\ge1,w\ge0$. Trial division for $1\le h\le7,\ 0\le w\le3$ gives the ordinary primes $3,7,19,31,79,127,199,499,1999$. Their combined path factors, taking $8/5$ at 3, equal
$$
 P_0=13107200000000/4901062098933 .
$$
For all remaining pairs put $v=2^h5^w$. Either $h\ge8$ or $w\ge4$, and $v\ge256$. The log cost per possible path is at most $2/(v-2)\le(256/127)/v$. Summing the two geometric tails, allowing their overlap twice, bounds the log cost by
$$
 t_0=\frac{256}{127}\left(\frac5{512}+\frac1{500}\right)=\frac{753}{31750}.
$$
Thus all paths starting at genuine leaves contribute at most
$$
 P_0e^{t_0}\le P_0/(1-t_0)=416153600000000000/151918221880626201<11/4.
$$

**Extra path starts.** An ordinary parent of $r$ must be an odd number $2jr-1$. At $r=3$ the smallest permissible parent is 11 and the second is at least 17. At $r\ge7$ the second is at least $4r-1$. Because the smallest designated parent was retained, every cut parent is at least 17. They are distinct: a parent designates only one child. Sorting their labels gives $b_j\ge\pi_j\ge 2j+15$, so their total factor is bounded above by
$$
 \prod_{j=1}^K\frac{\pi_j+1}{\pi_j-1}\le
 \prod_{j=1}^K\frac{j+8}{j+7}=(K+8)/8.
$$
Multiplication proves (3).

For $E\ge1$, (4) is positive for all $a,e\ge1$: $D\ge3^E$ and $c(a,e)\le9/10$; at $E=1$ the denominator $(99/40)(1+E/8)$ is already less than 3 and its multiplicative growth thereafter is less than 3. This independently excludes every collision from a candidate meeting *both* weak budgets. In (4) a large repeated prime, several collisions at different primes, or one valuation greater than one can substantially increase $\log D$ without increasing $K$ at all.

## Specific examples

At $(a,e)=(4,7)$ the two actual sources are $17$ and $78126=2\cdot3\cdot29\cdot449$. The ordinary primes are $3,17,29,449$. Exactly three distinct ordinary primes supply the same target $3$: their shifted factors are $18=2\cdot3^2,\ 30=2\cdot3\cdot5,\ 450=2\cdot3^2\cdot5^2$. The five-source supplies an additional copy of 3. Thus $c_3=6$, $E=5$, $D=243$, $K=2$. Here $B_2=6,\ B_5=3$, and $c(a,e)F(U)=486/625$ from (1). This is a genuine pair of source integers, not a unitary perfect number. At $(a,e)=(10,6)$ three ordinary primes $13,41,601$ each supply $7$, showing the phenomenon with a target different from 3.

In the actual Wall unitary perfect number the *distinguished* target 5 has exponent 4. In the source-product equation its incoming contributions are $v_5(2^{18}+1)=1,\ v_5(19+1)=1,\ v_5(79+1)=1,\ v_5(109+1)=1$. Thus four genuine distinct suppliers to a repeated odd prime are compatible with unrestricted unitary perfection. The ordinary-singleton obstruction cannot be applied to a distinguished hub.

For standard estimates used only in the optional logarithmic refinement, see [Mertens estimates, AMS Graduate Studies in Mathematics 160, chapter 1](https://www.ams.org/bookstore/pspdf/gsm-160-prev.pdf). The matching proof and finite leaf calculation were independently reviewed by two other researchers.

[Independent checker](verify_collisions.py) recomputed all 640 pairs of the rectangle $1\le a\le32,\ 1\le e\le20$ from the [prior factor certificates](../global-budget-20261204/pseudoforest_factors.json). Three distinct traversal schedules, breadth-first waves, smallest pending prime, and largest pending prime, returned identical label sets and valuation vectors for every pair. Exactly 492 pairs had a target with at least three distinct *ordinary parent primes*, and in 94 pairs one such target exceeded 3. For the separate, numerically H2-eligible $(134,43)$ instance there were sixteen distinct ordinary parents of 3, these contributed 23 occurrences, and the five-source contributed one more, so $c_3=24$. On all rectangle rows the verifier checks the weighted identity (1), a maximum matching, the path decomposition, (3), and all edge multiplicities. The checked grids are finite experiments. The matching and order-independence proofs give the unrestricted-in-$a,e$ assertions.

For provenance, the 22 files of the preceding global-budget report were recovered from the main-branch connector and compared with the current checkout by computing each Git blob hash locally; all 22 matched. The shared ledger read during this audit had blob f01378126c47b66b959bdff7bdd321cab2722c34, including the separately developed near-quadratic and all-divisor-order results. Earlier complete factorizations were replayed through their certified representation; no independent primality oracle is an input to the matching proof.

## A finite forest with odd abundancy exceeding two

The independent-leaf and unique-supply conditions alone permit an odd abundancy exceeding 2. Consider the set
$$
\begin{split}
S=\{&3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,487,\\
&499,823,997,1249,1279,1459,1993,1999,2503,2539,2557,2917,4999\}.
\end{split}
$$
All 29 labels are prime, and every label greater than 3 lies in the residue class 1 modulo 6. Remove the powers of 2 and 5 from $\prod_{p\in S}(p+1)$. The remaining factors occur to exponent one and belong to $S$. The label 3 has no incoming ordinary edge. Direct multiplication gives
$$
\prod_{p\in S}\left(1+\frac1p\right)
=\frac{1125899906842624000000000000000000000}{562855524995554946869694753048303451}>2.
$$
In the reduced fraction the numerator exceeds twice the denominator by $188856851514106260610493903393098$. This rules out a uniform upper bound of 2 derived solely from hereditary inclusion of ordinary children, their unique incoming supply, isolation of 3, and the residue condition modulo 3.

The source congruences exclude this specific set. The root 1999 occurs in no shifted ordinary label, and $2^{999}\equiv5^{999}\equiv1\pmod{1999}$. Both orders are odd, so neither source can supply this root. The function forest_relaxation in [the checker](verify_collisions.py) verifies primality by trial division, the exact factor multiplicities and the rational product using integer arithmetic.
