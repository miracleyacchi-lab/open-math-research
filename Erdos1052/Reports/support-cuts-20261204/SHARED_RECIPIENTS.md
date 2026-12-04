# When different primitive demands have distinct representatives

Pairwise disjointness of primitive divisor sets is not a general property of the numerators. For example $3^2+1$ and $7^2+1$ both have 5 as a primitive divisor of order 4. This arithmetic example does not assert that those two rows occur in a solution. Exact perfection demands enough capacity at 5 for each occurrence; the five known examples have at most one repeated odd base. The following uniform size cut yields actual distinct representatives under quantitative hypotheses, without imposing disjointness on the sets.

## Shared divisors, including their powers

Let $p_1,\ldots,p_s$ be distinct primes, let $b_i\ge1$ divide $T$, and let $D$ be an **odd** common divisor of all $p_i^{b_i}+1$. If $k=\omega(D)$, then
$$ D\le \left(\prod_{i=1}^s p_i\right)^{\lfloor(2T^k)^{1/s}\rfloor}. \tag{1} $$
In fact every monomial $x=\prod p_i^{j_i}$ maps to a unit modulo $D$ with $x^T=(-1)^{\sum j_iT/b_i}$ there. The sign is common to every prime power exactly dividing $D$. At each odd prime power there are at most $T$ roots of either fixed sign since its multiplicative group is cyclic. By CRT there are at most $2T^k$ possible residues. Take the box $0\le j_i\le\lfloor(2T^k)^{1/s}\rfloor$. By unique factorization it contains strictly more than $2T^k$ distinct integers. If its largest element were smaller than $D$, these would give distinct residues. The empty-modulus case $D=1$ is immediate. The argument still works if some exponents $b_i$ are small or if the selected divisors are imprimitive.

In particular if $s$ sources feed one odd target $q$ to depths at least $v$, their common $q^v$ cannot exceed $(\prod p_i)^{\lfloor(2T)^{1/s}\rfloor}$. Sorting the incoming valuations by size, apply the same inequality for each prefix with its own least common multiple $T$. This bounds a high-multiplicity overlap even when the true target exponent is unknown.

## A matching theorem for full primitive parts

Take a finite family $I$ of **distinct pairs** $(p_i,b_i)$, $b_i\ge2$, all $p_i$ primes. Let $Z_i$ be the primes of exact order $\operatorname{ord}_q(p_i)=2b_i$ and $A_i=\prod_{q\in Z_i}q^{v_q(p_i^{b_i}+1)}$. Empty products equal 1. One prime base may occur in several different pairs. For different bases put
$$ K_{ij}=(p_ip_j)^{\lfloor\sqrt{2\operatorname{lcm}(b_i,b_j)}\rfloor},\qquad
 K_i=\max(\{K_{ij}:j\in I,\ p_j\ne p_i\}\cup\{1\}). $$
If $A_i>K_i^{|I|-1}$ for every $i$, then there are **pairwise distinct** primes $q_i\in Z_i$, one per packet.

For any nonempty subset $J$ with only $d<|J|$ distinct targets, assign each of its targets to an incident packet of maximum incoming valuation (ties arbitrary). There is an ownerless packet $i$. Each $q\in Z_i$ is also primitive for its owner $j$; the owner's base differs from $p_i$ because an order cannot have two distinct values for the same base. Hence $q^{v_q(p_i^{b_i}+1)}$ divides both source numerators. Bound each such prime power by (1) with $s=2$, $T=\operatorname{lcm}(b_i,b_j)$, $k=1$. Consequently $A_i\le K_i^d\le K_i^{|I|-1}$, a contradiction. Hall's marriage theorem gives the matching. In applications one can use the same test with $K_i$ and $|J|$ recomputed for individual subsets. This applies directly to any full or divisor packet with $b_i\mid v_{p_i}(N)$ and $v_{p_i}(N)/b_i$ odd, since then $q_i\mid\sigma^*(N)$ and $q_i$ must already divide an exact solution $N$. It improves a counting test by certifying that selected packets cannot be compressed into fewer support vertices.

**A size criterion without factoring.** For $b\ge2$ with $n=2b$, the primitive part obeys
$$ \log A(p,b)\ge \varphi(2b)\log p-2-\log(2b). \tag{2} $$
Indeed $\Phi_n(p)=\prod_{d\mid n}(p^d-1)^{\mu(n/d)}$. The discrepancy between its logarithm and $\varphi(n)\log p$ is at most $\sum_{d\ge1}-\log(1-2^{-d})\le2$. A primitive odd prime has its entire $v_q(p^b+1)$ in $\Phi_{2b}(p)$ by factoring $p^{2b}-1$ and excluding every proper divisor. For a nonprimitive odd $q\mid\Phi_n(p)$ let $f=\operatorname{ord}_q(p)\mid n$. Möbius inversion of $v_q(p^{fu}-1)=v_q(p^f-1)+v_q(u)$ shows a positive contribution when $n>f$ only for $n/f$ a positive power of $q$, and the contribution is then 1. For $q=2$, $p$ odd, $\Phi_n(p)\equiv\Phi_n(1)\pmod2$; for $n>1$ the latter is a prime if $n$ is a power of that prime and 1 otherwise. This follows by induction in $\prod_{d\mid n,d>1}\Phi_d(1)=n$. Thus only $n=2^j$, $j\ge2$, is possible and then $p^{n/2}+1\equiv2\pmod8$. For $p=2$ all these cyclotomic values are odd. This proves that the whole imprimitive part divides $\operatorname{rad}(n)\le n$, proving (2), including the small Zsigmondy exception where its right hand side need not be positive.

In particular, for $h$ distinct fixed source bases raised to the same $t$, or uniformly for bases $p_i\in[x,x^C]$ with $x\ge2$ and fixed $C$, **all sufficiently large $t$ give a matching of the full-order primes**. Quantitatively it suffices that
$$
 \varphi(2t)\log x-2-\log(2t)>2(h-1)\sqrt{2t}\,C\log x .
$$
The admissible family size can grow on the order of $\varphi(2t)/\sqrt t$ with a small enough constant depending on $C$. This tends to infinity since $\varphi(n)\gg_\epsilon n^{1-\epsilon}$, which follows by multiplying $(p-1)\ge p^{1-\epsilon}$ for sufficiently large primes and keeping the finite small-prime constants. Heterogeneous exponents of unconstrained least common multiples, unbounded ratios of base heights, and the possibility that arbitrarily many target primes fit within the support remain unresolved. The matching is a transversal; it does not make the full primitive sets disjoint.

[Finite monomial injection and ownerless-product inequalities in Lean](SharedRecipient.lean) · [Independent factor and path checks](verify_affine_shared.py) · [Kernel replay](AFFINE_SHARED_KERNEL.txt). Cyclicity, CRT, unique factorization, Hall's theorem and the cyclotomic valuation argument above are paper inputs.

**Distinct high recipients in a common exponent band.** Fix $0<\kappa<1/104$. By the uniform [Stewart valuation estimate, equation (3) in the order-mass argument](ORDER_MASS.md), among primes of order $2t$, those at most $L=2t\exp(\kappa\log(2t)/\log\log(2t))$ contribute only $o(\varphi(2t)\log p)$ to the logarithm of the primitive part, uniformly in the base $p$. The matching proof works verbatim on any designated subsets of $Z_i$ once $A_i$ is replaced by the product over that subset. Therefore there exists $c_C>0$ such that, for all sufficiently large $t$ and any $h\le c_C\varphi(2t)/\sqrt t$ distinct bases $p_i\in[x,x^C]$, each full-order packet can be assigned a **different** prime $q_i>L$. All $q_i$ are $1\bmod 2t$. In an exactly support-closed system its maximum prime $P$ thus exceeds $L+2t(h-1)$, and there are at least $h$ distinct occupied targets above $L$. This uses set closure alone for the last step. It is complementary to the multiplicity-weighted cut in the order-mass argument. Nothing forces a common large-exponent band of this kind to occur in every hypothetical infinite sequence.

## Almost complete matching in a wider range

At a given target $q$, sort the valuations of its primitive arrivals in nonincreasing order $v_1\ge\cdots\ge v_s>0$, for rows with the same index $t$ and base at most $Y$. For every $1\le j\le i$, apply (1) to any $j$ of the first $i$ bases with $D=q^{v_i}$. This gives
$$ v_i\log q\le j\lfloor(2t)^{1/j}\rfloor\log Y. $$
Therefore, with an absolute constant,
$$ \sum_{i=2}^s v_i\log q\ll (\sqrt t+s\log(2t))\log Y. \tag{3} $$
Indeed use $j=2$ on the second row, $j=3$ on ranks from 3 to $\lceil\log(2t)\rceil-1$, and $j=\lceil\log(2t)\rceil$ beyond that (adjust a constant for small $t$). The middle contribution is $O(t^{1/3}\log(2t))=O(\sqrt t)$.

Let the $h$ sources satisfy $x\le p_i\le x^C$, $x\ge2$. Keep only their primitive targets above the Stewart threshold $L$ defined above and denote the maximum matching size by $\nu$. Uniformly in the base choices and $h$, for large $t$,
$$ h-\nu\ll_C h\frac{\sqrt t+h\log(2t)}{\varphi(2t)}. \tag{4} $$
For a subset of $s$ rows with only $d<s$ distinct large targets, assign each target to a row of maximal valuation. At least $s-d$ rows have no assigned target. Their large packet masses are each at least $\varphi(2t)\log x/2$ for large $t$ by the uniform full-order estimate. At every target all their valuations lie amongst the secondary arrivals counted in (3), including ties handled by retaining one chosen maximum. Sum (3) over these $d$ targets and use $d<s\le h$. This bounds $s-d$ by the right hand side of (4) for every subset. The deficiency form of Hall gives (4), or equivalently one may give every row access to the same extra dummy targets in number equal to the maximum deficiency.

In particular for $h=o(\varphi(2t)/\log(2t))$ one can select distinct large full-order targets for $(1-o(1))h$ of these rows. For smaller $h\ll_C\varphi(2t)/\sqrt t$ with a sufficiently small constant, the earlier direct ownerless-row argument gives **all** $h$. The claim with any primitive targets, at no cutoff, follows by (2) and the same proof without Stewart's estimate.

## A top-down cut without a common-exponent assumption

Let a finite support of maximum prime $P$ contain all primitive targets for $h$ selected packets $(p_i,b_i)$, with $x\le p_i\le x^C$. Put $V=\min_i\varphi(2b_i)$ and assume $\min_i b_i$ is sufficiently large. Consider only primitive targets
$$ q>2b_i\exp(\kappa\log(2b_i)/\log\log(2b_i)) $$
on each respective row. Their maximum matching size satisfies
$$
 h-\nu\ll_C h\frac{\sqrt P+h\log(2P)}{V}.                 \tag{5}
$$
Moreover all $h$ packets can be matched if $V>4C(h-1)\sqrt P$ (and all $b_i$ are large enough for each large primitive part to have at least half of the expected log mass). The restriction on minimum index depends on $\kappa$. At **each individual recipient** $q$, every incident $b_i$ divides $(q-1)/2$, and no two incident packets have the same base. Apply the monomial box at this single prime power with the local exponent $T=(q-1)/2$ in place of a global least common multiple. The secondary valuations have total log mass $O((\sqrt P+h\log(2P))\log Y)$ by the derivation of (3), with $Y=x^C$. The pairwise bound is at most $2\sqrt P\log Y$. The two Hall arguments apply with these bounds and with $V\log x/2$ guaranteed mass on every row. This is uniform even when the least common multiple of all the chosen indices is huge. In particular heterogeneous groups with $V\gg\sqrt P$ and $h=o(V/\log P)$ admit asymptotically full matchings if $\sqrt P=o(V)$. The inequality permits $P$ to grow together with the support and is not an upper bound for the total anchor count.
