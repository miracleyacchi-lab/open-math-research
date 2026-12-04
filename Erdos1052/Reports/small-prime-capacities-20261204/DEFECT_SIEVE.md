# Weighted hereditary sieve for the supply of 3

For a prime $p$ define the integer $D(p)$ by $D(2)=D(3)=D(5)=0$ and, for $p>5$,
$$
 D(p)=\mathbf1_{p\equiv2\;(3)}+
            \sum_{q>5,\ q\mid p+1} v_q(p+1)D(q).
$$
Every child is smaller than its parent. The tree in this definition is unfolded with multiplicities. For an arbitrary input prime, identifying equal labels would change the definition. Its value counts occurrences of primes greater than 5 congruent to 2 modulo 3; each such occurrence would demand at least one copy of 3.

**Theorem.** There exist absolute constants $0<\sigma<1$ and $\lambda>0$ with
$$
          C:=\sum_{p\text{ prime}} e^{-\lambda D(p)}p^{-\sigma}<\infty. \tag{1}
$$
In particular there exist absolute $c,\eta>0$ such that among primes $p\le x$, at most $O(x^{1-\eta})$ satisfy $D(p)\le c\log x$. The same single set $\{p:D(p)\le1\}$ contains every ordinary label in **all** exact FiveSupport forests, for odd and even exponents alike, and its $\sigma$-sum is finite. The earlier [hereditary sieve](../global-budget-20261204/EXCEPTIONAL.md) proved this summability for the primes having $D=0$ and confined the exceptions to one path within each actual forest. Equation (1) controls the union of possible exceptional paths and all levels $D>1$.

## Proof

Let $P=\{p:D(p)=0\}$ and let $T$ be its multiplicative semigroup, including 1. These are the same prime set and semigroup used in the earlier proof. We use two of its proved statements. First, there exists $s_0<1$, $s_0>0$, such that $\sum_{p\in P}p^{-s_0}<\infty$. Consequently $\sum_{m\in T}m^{-s_0}<\infty$ by the Euler product. Second, for some fixed $y\ge11$, $Q=\prod_{l\le y,\,l\text{ prime}}l$, and the set $U$ of units mod $Q$ avoiding $-1\bmod l$ for $l\le y$ outside $P$, the matrix
$$
 M_s(i,j)=\sum_{m\in T,\;im-1\equiv j\;(Q)}m^{-s},\qquad i,j\in U,
$$
satisfies $\max_j\sum_i M_1(i,j)<1$. This is the full-semigroup matrix in equation (2) of the cited proof. It follows by removing one dyadic multiplier per column at the missing prime 11. The entries are continuous for $s_0<s\le1$ by the summable majorant above. Fix $s_0<\sigma<1$ with column sums still strictly below 1. Choose fixed $Y>y$ so that $(1+1/Y)\max_j\sum_i M_\sigma(i,j)=\rho<1$. Write $L=\sum_{m\in T}m^{-\sigma}$.

Use a weight $u^{D(p)}p^{-\sigma}$ on each prime with $D(p)>0$, with $0<u<1$ to be fixed. Call a child with $D(q)>0$ marked and count each occurrence separately. A marked prime is a seed for this proof if it is at most $Y$, has no marked children, has one marked child $q\le Y$, or has at least two marked children. Every other marked prime is $p=mq-1$, $m\in T$, with precisely one marked occurrence $q>Y$ and $q<p$. Such a $p$ exceeds $Y$ and belongs to a class in $U$: its successor sum has no small factor outside $P$, since $q>y$. Its weight is at most $(1+1/Y)m^{-\sigma}$ times the weight of $q$. This bound also covers a new contribution from $p\equiv2\pmod3$, since $u<1$.

For seeds of total weight $S$, the total weight of the seeds and all successive extensions with precisely one marked child $q>Y$ is at most $K_1 S$ for a fixed $K_1$. Indeed the first step, with arbitrary seed residue, costs at most $(1+1/Y)L S$ in total, and puts the output in $U$. The later steps form vectors of mass by output residue. Their maximum coordinates contract by $\rho$ per step, and the total vector mass is at most $|U|$ times its maximum coordinate. Summing the geometric series proves the bound. Primality and uniqueness of the available $m$ are not needed for the upper estimates.

For rigor in the nonlinear estimate, let $V_h$ be the total weight of marked primes whose full descending tree above the three base primes has height at most $h$, with $V_0=0$ for empty trees. In a tree of height at most $h$, peel off the initial vertices with exactly one large marked child until reaching a seed. For the seeds at height at most $h$, those $p\le Y$ cost $O_Y(u)$. If there is no marked child, then $D(p)=1$ and $p=m-1$ with $m\in T$, so these cost at most $2Lu$. A seed with one marked $q\le Y$ costs $O_Y(Lu)$ summed over its possible multipliers. In the remaining case write $p+1=m q_1\cdots q_j$ with $j\ge2$ counting marked occurrences. Then $D(p)\ge\sum_iD(q_i)$ and the children have height at most $h-1$. Extending to all ordered lists and all $m\in T$ bounds their total weight by $2L\sum_{j\ge2}V_{h-1}^j$. The factor two covers $(p+1)^\sigma/p^\sigma$. The extension estimate now yields, for a fixed $K\ge1$ and whenever $V_{h-1}<1$,
$$
 V_h\le K\left(u+\frac{V_{h-1}^2}{1-V_{h-1}}\right).
$$
Choose $0<\delta<1/2$ so that $K\delta/(1-\delta)\le1/2$, and $0<u\le\delta/(2K)$. Induction gives $V_h\le\delta$ at every height. Every prime has finite height, giving (1) with $\lambda=-\log u$ on adding back the unmarked prime sum. For the counting assertion, if $p\le x$ and $D(p)\le c\log x$, its contribution to (1) is at least $x^{-\sigma-c\lambda}$. Take $0<c<(1-\sigma)/\lambda$.

There is also an elementary upper bound $6^{D(p)}\le p-1$ for every prime $p>5$. Write $\epsilon=\mathbf1_{p\equiv2\;(3)}$ and list the factors $q_i>5$ of $p+1$ with multiplicity. When the list is empty, $p-1\ge6^\epsilon$ immediately. Otherwise,
$$p-1\ge 2\cdot3^\epsilon\prod_iq_i-2\ge6^\epsilon\prod_i(q_i-1),$$
using $\prod_i(q_i-1)\le\prod_iq_i-1$. Induction proves the bound. In particular $D(p)$ has order $\log p$ for every prime outside a set of size $O(x^{1-\eta})$ up to $x$, with absolute lower and upper constants. This counts contributions in the multiplicity-unfolded tree, not necessarily distinct prime labels for arbitrary primes.

## Charging disjoint branches to actual prime-power capacities

For an exact unitary perfect $N$, distinguish every prime power with base in $\{2,3,5\}$ dividing $N$, and every repeated odd base $r>5$. Denote their bases by $S$ and define residual capacities
$$
 t_r=v_r(N)-\sum_{b\in S}v_r(b^{v_b(N)}+1)
 \quad\bigl(r\in\{3\}\cup\{s\in S:s>5\}\bigr).
$$
Use this formula for $r=3$ also when $3\nmid N$. Valuation of exact perfection gives $t_r\ge0$ for these odd targets. Stop the ordinary source trees at $S$. Ordinary targets are singleton primes and have exactly one incoming occurrence. For any set $A$ of pairwise incomparable ordinary vertices,
$$
   \sum_{p\in A}D(p)\le T_N:=t_3+\sum_{r\in S,\;r>5}t_rD(r). \tag{2}
$$
To prove (2), expand the recursion only at ordinary vertices until reaching $S$. Their subtrees are disjoint. The indicator sum is at most the number of copies of 3 supplied by ordinary vertices, at most $t_3$. At a repeated base $r>5$ retain $D(r)$ for each incoming boundary occurrence. Across the disjoint trees these occur at most $t_r$ times. This proves (2) without supposing repeated targets have distinct suppliers.

If $n=|A|\ge1$, the arithmetic-geometric mean inequality in (1) and (2) gives
$$
 \boxed{\quad n\log(n/C)\le
          \sigma\sum_{p\in A}\log p+\lambda T_N.\quad} \tag{3}
$$
In particular, if every label is at most $Z$ and all repeated odd bases are 3 and/or 5, then $\lambda t_3\ge n\log(n/(CZ^\sigma))$. Thus more than $CZ^\sigma$ independent branches among modest-sized labels impose a positive lower bound on the required supply of 3 even when the exponent of 3 is free. For an arbitrary $N$ the foreign repeated-base term in (2) cannot be discarded.

In FiveSupport $T_N\le1$ because 3 is an ordinary singleton or absent; when a distinguished numerical source already supplies 3, $T_N=0$. In any antichain below a single source $b^t+1$, the product of all its labels is at most $b^t+1$. Indeed descent replaces an ordinary $p$ by the product of its ordinary children, at most $(p+1)/2\le p$, and taking subsets only decreases the product. Equation (3) gives $n\log(n/C)\le\sigma\log(b^t+1)+\lambda$ for either source in FiveSupport. Throughout $t\to\infty$ at fixed $b=2$ or 5 the width is therefore at most $(\sigma\log b+o(1))t/\log t$. This is independent of the other source exponent and holds at any depths. The original problem also permits few independent vertices with arbitrarily large labels, or heavy supply to foreign repeated bases. The estimates above give no contradiction there and no confinement of the two exceptional residue classes to finitely many indices.

[Exact finite controls](verify_defect_sieve.py) · [output](DEFECT_CHECKS.txt). The [Lean integer induction step](UnfoldedDemand.lean) verifies the bound for a prime row from the list of its children, with multiplicity, their verified smaller bounds, and the factors 2 and 3 in the row. [Lean 4.33.1 kernel output](UNFOLDED_DEMAND_LEAN_LOG.txt). The weighted sieve and its antichain corollary are paper proofs.

## Simultaneous theorem for every odd prime through 31

Let $L_0=\{3,5,7,11,13,17,19,23,29,31\}$. For each $l\in L_0$ replace the indicator in the recursion by $\mathbf1_{p\equiv-1\;(l)}$, retaining the three stopped primes $2,3,5$; call the resulting function $D_l$. There are constants $0<\sigma_*<1$, $\lambda_*>0$ such that
$$
 C_*:=\sum_p p^{-\sigma_*}\exp\!\left(-\lambda_*\min_{l\in L_0}D_l(p)\right)<\infty. \tag{4}
$$
Outside a single exceptional set of $O(x^{1-\eta_*})$ primes $p\le x$, all ten unfolded demands are simultaneously at least $c_*\log x$, for some positive constants. In particular a prime of a hypothetical large forest escaping this normal behavior at merely one target already belongs to a power-sparse set.

Here are the two inputs for the zero-demand set $P_l$, to check that changing the target in the preceding proof is justified. Every prime $r>5$ with $r\equiv-1\pmod l$ is missing. For $p>5$ in $P_l$, its successor has no missing factor. On the interval $[x,2x]$ sieve out 0 at primes up to $z=x^{1/16}$ and also $-1$ at these missing primes. The omitted-class large sieve gives $O_l(x/(\log x)^{1+1/(l-1)})$. Indeed the elementary denominator truncation in the prior proof uses at most two omitted classes at each prime, so its expected log divisor is at most $2\log z+O(1)$ for cutoff $\lfloor\sqrt x\rfloor$. At least a fixed positive fraction of the Euler product survives, and the additional omitted classes contribute $(\log z)^{1/(l-1)}$ by Mertens in the indicated fixed progression. The dyadic harmonic sum for $P_l$ therefore converges. [Large sieve, Lemma 1](https://math.colgate.edu/~integers/u91/u91.pdf) · [Williams, Mertens' theorem for arithmetic progressions](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)

For each target $l$, respectively in the increasing order above, the primes
$$
                11,19,13,131,181,67,37,827,173,61
$$
are $-1\bmod l$, and 2 has full order mod each of them. Thus each is a missing prime; call the corresponding prime $b$. With $B_l=\prod_{p\in P_l}(1-p^{-1})^{-1}$, the earlier column estimate (2) in [the hereditary matrix proof](../global-budget-20261204/EXCEPTIONAL.md) applies with $2^{-(b-2)}/B_l$ in place of $2^{-9}/B$. In detail, for a column $j$ set $d=(j+1,Q)$ and $v=(j+1)/d$. Since $b\nmid j+1$, one may choose $0\le i\le b-2$ with $2^i=-v\bmod b$, which rules out that cofactor for every unit lift of the parent residue. Taking $y\ge b$ sufficiently large gives column sums strictly below one. The argument in the same reference from 'Passing through the exponent one' uses only the convergent harmonic sum, this strict column contraction, and closure of $P_l$ under prime factors of $p+1$ at $p>5$. All three properties have just been verified. It follows that $\sum_{p\in P_l}p^{-s_{0,l}}<\infty$ for some $s_{0,l}<1$. The marked-child argument above yields (1) for $D_l$ with constants $\sigma_l,\lambda_l$. Choose the maxima of those constants over $L_0$. Finally the maximum of ten nonnegative weights is at most their sum; this proves (4). The finite witness primality and full orders are verified in the Python control.

For any exact $N$ and an antichain $A$ as in (2), define
$$
 t_l=v_l(N)-\sum_{b\in S}v_l(b^{v_b(N)}+1),\qquad
 T_{N,l}=t_l+\sum_{r\in S,\,r>5}t_rD_l(r).
$$
Each odd $t_l\ge0$. Disjoint expansion gives $\sum_{p\in A}D_l(p)\le T_{N,l}$ separately for every target. Thus equation (3) with $C_*,\sigma_*,\lambda_*$ holds for each $T_{N,l}$ separately, and in particular with $\min_l T_{N,l}$. The statement also works if some target is absent from $N$, when its residual capacity is zero. It does not assume the unfolded tree of a repeated base actually occurs: the explicit boundary term retains its formal demand instead.
