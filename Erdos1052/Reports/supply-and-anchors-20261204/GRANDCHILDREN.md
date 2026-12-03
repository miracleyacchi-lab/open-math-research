# Distinct terminal descendants and subpolynomial counts of prime layers

In the odd-exponent FiveSupport branch, fix any prime divisor $t>5$ of the five-exponent $e$. The five-layer $C_t=(5^t+1)/6$ is the product of its distinct ordinary prime roots $p$. Each has $\operatorname{ord}_p(5)=2t$. Write $p+1=2^{h_p}5^{w_p}J_p$ and let $M_t=\prod_{p\mid C_t}J_p$. Distinct roots consume disjoint ordinary children, including across the binary and five sources. In this note all logarithms are natural. The [all-divisor order report](../all-divisor-order-20261204/README.md) proves the packet decomposition for all $d>1$ dividing $e$. Its bounds using $d/\operatorname{rad}(d)$ alone do not distinguish a typical prime index.

The number of distinct prime binary indices $q\le x$ admitting $M_{2,q}\le Cq^A$, for any fixed positive $A,C$, is at most
$$
 \exp\!\big[O_{A,C}((\log(3x))^{2/3}\log\log(9x))\big]=x^{o(1)}.\tag{1}
$$
This includes both exceptional binary classes $67,3649\bmod5000$ at quadratic budget. The same bound holds for prime five-indices $t\le x$ with $M_t\le Ct^A$, even as the full $e$ and the binary forest vary. The estimate uses a different descendant terminal for each internal root and works at all fixed polynomial budgets. The previously obtained [fixed-power saving](../global-budget-20261204/EXCEPTIONAL.md) for the exceptional binary classes used a prime set common to all solutions.

Except at $o(x/\log x)$ odd five-indices up to $x$, no nonbase root of the exact-order packet can be a leaf. At all other prime five-indices $\log M_t\gg(\log t/\log\log t)^{3/2}$. For every fixed prime $b$ in the five-exponent, its tower of layers $1\le j\le m$ instead costs $\log K_{b^m}\gg_b m^3/(\log m)^{3/2}$. All are lower growth constraints on products that can vary without an absolute upper bound.

## Counting all possible childless five-roots simultaneously

First allow any odd index $d>1$. Count primes $p$ of exact 5-order $2d$ with $p+1=2^h5^w$, $h\ge1,w\ge0$. Such a prime determines its index $d$ uniquely.

If $w>0$, then $p\equiv-1\bmod5$ makes 5 a quadratic residue modulo $p$ by quadratic reciprocity. The even order of 5 then divides $(p-1)/2$, so $h=1$. Write $d=bw+c$ with $0\le c<w$. From $2\cdot5^w\equiv1\bmod p$ and $5^d\equiv-1\bmod p$ one obtains $p\mid 2^b+5^c$. Therefore $2^b\ge2\cdot5^w-1-5^{w-1}>5^w$. In particular $w^2<d\log_5 2$. There are $O(\sqrt{x})$ possible labels of this type throughout $d\le x$.

If $w=0$, then $p=2^h-1$ with $h$ a prime. Since $p\le5^d+1$, first $h=O(d)$. In fact $h=o(d)$ uniformly along these pairs with $d\to\infty$. The integer $p$ divides both $2^h-1$ and $5^{2d}-1$. The $S$-unit gcd theorem gives
$$
 \log\gcd(2^h-1,5^{2d}-1)=o(\max(h,d))
$$
as both indices tend to infinity. Indeed the exceptional translates have equations $u^i v^j=c_0$ with fixed $(i,j)\ne(0,0)$, and $u=2^h,v=5^{2d}$; the valuations at 2 or 5 bound one of $h,d$ on each translate. Bounded $h$ supplies just finitely many pairs. Comparing with $\log(2^h-1)$ proves the claim. For every fixed $\epsilon>0$ all the remaining $d\le x$ have $h\le\epsilon x$. The prime number theorem bounds their total number by $\pi(\epsilon x)+O_\epsilon(1)$. Letting $\epsilon$ tend to zero shows the total number of **pairs** $(d,p)$ of either type, with $d\le x$, is $o(x/\log x)$. This establishes the first assertion concerning ordinary children. [Corvaja and Zannier, Propositions 2–3, with the gcd inequality (2.8)](https://arxiv.org/pdf/math/0311030).

## Distinct terminal witnesses cost a power of the root count

In any exact FiveSupport forest of either parity, take an arbitrary set of $I$ internal true roots. Write $K$ for the product of their ordinary child products. Then
$$
 \boxed{\log K\ge(\log 2)\big(\tfrac23 I^{3/2}-I\big).}           \tag{2}
$$
For each root select any ordinary child. These children form an antichain, since all underlying roots are pairwise incomparable. The subtrees below them are mutually disjoint by uniqueness of ordinary supply. In each subtree choose a terminal vertex, possibly the selected child itself. This associates $I$ different terminals to the selected children, each at most the corresponding child because ordinary edges strictly descend.

A terminal label $z$ satisfies $z+1=2^h5^w$ with $h\ge1,w\ge0$. The terminals of size at most $y$ arise from at most $n(n+1)/2\le n^2$ possible pairs, where $n=\lfloor\log_2(y+1)\rfloor$; indeed $h+w\le n$. If the selected children are $c_1<\cdots<c_I$, then the first $j$ require at least $j$ different terminals of size at most $c_j$. Hence $\log c_j\ge(\sqrt j-1)\log 2$. Sum over $j$, using $\sum_{j\le I}\sqrt j\ge\int_0^I\sqrt u\,du$ and $K\ge\prod c_j$. For a finite natural-number form, let $n\ge1$ be any integer. Then $K\ge (2^n-1)^{\max(0,I-n^2)}$: at most $n^2$ chosen children are below $2^n-1$. Given the list of distinct witness pairs and their bounds $2^h5^w\le c+1$, this precise finite product inequality was compiled and replayed in [TerminalGrid.lean](TerminalGrid.lean), with [kernel log](TERMINAL_GRID_LEAN_LOG.txt). The smooth description of terminal labels and injection into exponent pairs underlies the previously formalized [dyadic tail, ledger K25](../../LEDGER.md). Inequality (2) charges disjoint terminals against the actual child products rather than treating those products as arbitrary pairwise coprime integers.

## First nonbase leaf and a subpolynomial count of possible prime indices

Use either $N=4^q$, $d_0=5$, $M=M_{2,q}$ and $z=q>5$ prime, or $N=5^t$, $d_0=2$, $M=M_t$ and $z=t>5$ prime. In the first case the ordinary roots are precisely those of $(4^q+1)/5$. In the second the base prime 3 is reinserted into $5^t+1=2\cdot3 C_t$, and its child product is 1. Thus $N+1=d_0\prod_{i\le n}p_i$ with the ordinary roots strictly increasing. These statements hold even for the local layers of a larger index: the roots are a subset of the true ordinary roots of the full source, so their abundancy is below 2.

For $P_j=\prod_{i\le j}p_i$, $P_0=1$, the [full-source Matveev prefix inequality, Section 2](../paired-adic-growth-20261204/FIXED_ROOT_COUNT.md), gives an absolute effective constant $B$ such that
$$
 1+\log M+\log P_j\le(1+\log M)[B\log(3z)]^j.                    \tag{3}
$$
The underlying exponent of 2 is $2q$ in the binary case. The bound follows there by replacement of the unprocessed roots by their successors and iteration of the three-logarithm inequality. At $j=n$ the left side is at least $\log((N+1)/d_0)\gg z$.

Suppose $M\le Cz^A$. By (2) the internal root count $I$ is $O_{A,C}((\log(3z))^{2/3})$. For $j\le I+2$ equation (3) implies
$$
 \log P_j\le V(z):=\exp\big[B_{A,C}(\log(3z))^{2/3}\log\log(9z)\big]=z^{o(1)}
$$
with a fixed positive constant $B_{A,C}$. For large $z$ we must have $n>I+2$ or at least an earlier nonbase leaf, because exhausting the source in at most $I+2$ steps would give $\log((N+1)/d_0)\le V(z)=o(z)$. At least one of the first $I+2$ roots is a nonbase leaf (at most one is the base 3 and at most $I$ are internal). We may therefore choose a nonbase leaf $p$ with $\log p\le V(z)$.

* A true binary root has exact order $4q$ for 2 and hence $p\equiv1\bmod4$. At a leaf $p=2\cdot5^w-1$, $w>0$, and $q\mid(p-1)/2=5^w-1$. Thus $\operatorname{ord}_q(5)\le w\ll V(q)$.
* At a five-leaf with $w>0$, quadratic reciprocity gives the same representation and $t\mid 5^w-1$. At a pure leaf $p=2^h-1$ one has $t\mid 2^{h-1}-1$. Thus $\min(\operatorname{ord}_t(2),\operatorname{ord}_t(5))\ll V(t)$.

All primes $z\le x$ in either conclusion divide $\prod_{j\le C_1 V(x)}(2^j-1)(5^j-1)$ apart from finitely many small indices, for absolute $C_1$. Its logarithm is $O(V(x)^2)$, which bounds the number of distinct prime divisors up to a constant factor. This proves (1). The same reasoning covers any uniform budget $\log M\le g(z)=o((\log z/\log\log z)^{3/2})$ and gives $x^{o(1)}$ candidates with an exponent depending on $g$.

For a prime five-index without nonbase leaves, all $n-1$ nonbase roots are internal. If $\log M_t\le(\log t/\log\log t)^{3/2}$, using $j=n$ in (3) gives $n\ge(1-o(1))\log t/\log\log t$. Equation (2) therefore gives the asserted stretched-logarithmic lower bound. For larger $M_t$ the bound already holds.

## Combined reservation and the all-divisor five budget

Let $p_0=1+12kq$ be the actual marked binary root in the exceptional case, $J_0=1+6kq$ its child product, and $I'_2$ the number of other internal roots in the binary layer. For any distinct nonbase five-layer indices $d\mid e$, let $I_d$ and $M_d$ be the internal-root count and child product of that packet. All of these roots are incomparable also across the two sources. With $R=I'_2+\sum_d I_d$, (2) gives the joint bound
$$
 \log\!\left({M_{2,q}\over 1+6kq}\prod_d M_d\right)
   \ge (\log 2)\big(\tfrac23 R^{3/2}-R\big).                        \tag{4}
$$
The terminal witnesses in (4) are disjoint also from every ordinary descendant of $p_0$; the forbidden actual descendants can be deleted when counting the available terminal pairs. The argument follows the successor subtrees of the true roots and does not use a direct overlap of the two original source integers.

There is also a direct constraint on the intermediate multiplier $k$. Suppose $M_{2,q}\le Cq^2$, let $M'=M_{2,q}/J_0$, and put $m=\operatorname{ord}_q(5)$. Then for sufficiently large $q$,
$$
 \log(2+m)\ll_C [1+\log(1+q/k)]^{2/3}\log\log(9q).                 \tag{4a}
$$
Begin the full-source prefix in (3) with $p_0$ already processed, and sort the remaining roots increasingly. The prefix inequality still applies to each subsequent step: only the unprocessed suffix needed to be sorted in the replacement proof, and its remaining child product is at most $M'$. Its initial height is now $1+\log M'+\log p_0=O_C(\log q)$, since $6kq+1\le Cq^2$ and $p_0=12kq+1$. Inequality (2) bounds the remaining internal count by $O(1+(\log M')^{2/3})$. If these roots exhausted the packet before the first remaining leaf, iteration would bound $\log((4^q+1)/5)$ by $\exp(O_C((\log q)^{2/3}\log\log q))=o(q)$, which is impossible. For the first leaf, $m\ll\log p\le O_C(\log q)[B\log(3q)]^{1+I_2'}$. Using $M'\le Cq^2/(6kq+1)$ proves (4a). The elementary lower bound $m\ge\log_5(q+1)$ alone leaves intermediate multipliers possible.

As a further consequence, fix a prime $b>5$ and let $b^m\mid e$, $K=K_{b^m}=\prod_{j=1}^m M_{b^j}$, and $R=\sum_{j=1}^m I_{b^j}$. In the notation of [the all-divisor order report, M2](../all-divisor-order-20261204/README.md) put $u=\max(v_b(2^{b-1}-1),v_b(5^{b-1}-1))$. For $m>u$ its summed inequality reads
$$
 \tfrac12(m-u)(m-u+1)\log b\le R\log U +m\log(LU)
$$
where $U=2^{44}(1+\operatorname{bitlength}(b^m))$ and $L=3+\operatorname{bitlength}(K)$. If $\log K\le m^3$, then $\log U=\log m+O_b(1)$ and $\log(LU)=O_b(\log m)$. Therefore $R\ge(\frac12\log b-o(1))m^2/\log m$. Applying (2) across the entire set of roots yields
$$
 \liminf_{m\to\infty}{\log K_{b^m}\over m^3/(\log m)^{3/2}}
 \ \ge\ \tfrac23\log 2\left(\tfrac12\log b\right)^{3/2}.             \tag{5}
$$
If $\log K>m^3$, the normalized ratio already tends to infinity. The full exponent can have other prime divisors. The estimate strengthens the previous fixed-base quadratic logarithmic cost.

## What the many isolated binary leaves contribute to an abundancy upper bound

For a fixed binary index $q$, consider the leaves which themselves are true roots in its packet. They have the form $p_j=2\cdot5^{jm}-1$ with $m=\operatorname{ord}_q(5)$, $j\ge1$. A chain estimate attributing a potential factor $(p_j+1)/(p_j-1)$ to such a leaf changes to the exact isolated factor $(p_j+1)/p_j$ once it is known to be a true root. The ratio is $1-1/p_j$. Even if all possible $j$ were present, their reciprocal sum is $O(5^{-m})=O(1/q)$ by a geometric series and $q\mid5^m-1$. Thus localization of arbitrarily many such isolated leaves yields only a multiplicative $1+O(1/q)$ change to that particular estimate. A fixed saving through deeper binary vertices would require information about smaller internal subtrees.

The bounds do not guarantee a collision for every admissible $(q,e)$. Large actual child products can pay for a large number of disjoint terminals. The extraction of distinct witnesses from the exact forest and the analytic consequences (1)–(5) have paper proofs. The Lean file checks the finite product inequality after the witness data are supplied.
