# Contracting the singleton trees and eliminating arbitrary sets of odd sources

Let $N$ be any unitary perfect integer. Designate 2, every repeated odd prime, and optionally any further singleton primes as hubs $q_j$. Write $q_j^{t_j}\parallel N$, with hub 0 equal to 2. Each nondesignated singleton has a unique supplier counted with multiplicity. Tracing suppliers backwards reaches a hub because consecutive singleton suppliers strictly increase. Thus every singleton belongs to a unique disjoint source tree. Expand each hub block and its singleton descendants. Write $M_{ij}$ for the valuation at hub $q_j$ from tree $i$, and let $s_i$ be the log abundancy of its complete primary blocks, including hub $i$. Cancellation at singleton labels gives
$$
 \sum_i M_{ij}=t_j+[j=0],\qquad
 \sum_j M_{ij}\log q_j=t_i\log q_i+s_i,\qquad
 s_i>0,\quad\sum_i s_i=\log 2.
$$
These identities allow repeated supplies at all designated hubs.

Set $L=\operatorname{diag}(t_j+[j=0])-M$, $d_j=L_{jj}$. Its columns sum to zero. The source graph $i\to j$ for positive off-diagonal $M_{ij}$ is strongly connected. Indeed a nonempty proper closed collection of trees would give a product $1<D<N$ of complete prime-power blocks with $\sigma^*(D)\mid2D$. All ordinary outputs are inside the collection and all hub outputs stay inside by closure and global capacity. But $1<\sigma^*(D)/D<2$, ruling out that divisibility.

Take a nonempty set $S$ of odd hubs, set $B=L_{SS}$, $T_S=\det B$, $T_\emptyset=1$, $A=\operatorname{adj}B$ and $C=A M_{S,\bar S}$. These are integers. The principal determinants are positive. One proof reverses each off-diagonal supply edge and gives it its integer multiplicity. A column then represents $d_j$ choices of one edge out of $j$. The directed matrix-tree theorem, with the complement wired into a single root, counts exactly the choices on $S$ escaping $S$ without forming a cycle. Strong connectivity gives such a choice. In particular $1\le T_S\le\prod_{j\in S}d_j$.

For $i\in S$ one has $0\le A_{ij}\le A_{ii}=T_{S\setminus\{i\}}$. To see this, start from each $j\in S$ and follow reversed edges with probabilities proportional to multiplicity, killing the walk when it leaves $S$. It has finite expected lifetime because it can exit from every state in boundedly many steps with uniformly positive probability. Write $P_{ij}=M_{ij}/d_j$ for $i\ne j$ in $S$ and $P_{jj}=0$. Then $B=(I-P)\operatorname{diag}(d_j)$ and $(B^{-1})_{ij}$ is $1/d_i$ times the expected number of visits to $i$ starting at $j$, including time zero. This expectation is the hitting probability of $i$ before exit times the expectation from $i$. This proves the bounds.

Multiplying the equations for $S$ by the adjugate gives the integer-power interval
$$
 \boxed{q_i^{T_S}<\prod_{j\notin S}q_j^{C_{ij}}
             <2^{T_{S\setminus\{i\}}}q_i^{T_S}.}
$$
In fact the log of the middle-to-left ratio is $\sum_{k\in S}A_{ik}s_k$, strictly positive because the diagonal is positive. It is strictly less than $A_{ii}\log2$, since hub 2 lies outside $S$ and has positive abundancy. The exponent lists can be computed from the hub supply matrix alone. This works for unbounded anchor counts and for cycles among repeated odd sources.

When $S$ consists of all odd hubs, let $T_q$ denote the cofactor of the **full** $L$ with hub $q$ removed, so $T_S=T_2$. The vector of these cofactors lies in the right kernel of the column Laplacian, by the adjugate identity and the one-dimensional left kernel spanned by the all-ones vector. Consequently $C_{i0}=T_{q_i}$. Thus
$$
 0<T_{q_i}-T_2\log_2 q_i<T_{S\setminus\{i\}},\qquad
 \frac{T_2}{T_{S\setminus\{i\}}}\log_2 q_i < d_2
$$
where $d_2$ in the last display denotes the diagonal cost at the binary hub (index 0). The second inequality uses $C_{i0}\le A_{ii}\sum_{k\in S}M_{k0}=A_{ii}d_2$. In particular, writing $\pi=T_2/\prod_{j\in S}d_j$, one obtains $\pi d_i\log_2 q_i<d_2$. In the acyclic odd-hub case $\pi=1$. If all odd hub-to-hub transfers off the diagonal vanish, this simplifies further to the integer equality $M_{i0}=\lceil d_i\log_2 q_i\rceil$.

At H2 the one odd hub is 5. This last equality recovers the earlier exact binary/five-source ratio with $d_5=d(e)$; the source row includes the one factor 2 in $5^e+1$. The general result retains all the interactions between arbitrary repeated odd primes. It imposes an exact computable cost on a proposed matrix but does not bound its dimension.

[Directed weighted matrix-tree theorem](https://www.cip.ifi.lmu.de/~grinberg/t/25sg/diary.pdf#page=93) · [Exact integer checks](verify_hub_minors.py) · [Five known examples and the counterexample control](HUB_CHECKS.txt). Across all retained hub choices tested, there were 5168 strict intervals. With two odd hubs $p,q$, let $u=M_{pq}$, $v=M_{qp}$, $d_p=L_{pp}$, $d_q=L_{qq}$. Then $T=d_p d_q-uv$ and $C_{p0}=d_q M_{p0}+u M_{q0}$. The exponent $u\le d_q$ follows from the column sum. The [Lean integer inequality](TwoHubElimination.lean) proves the multiplicative step from two rational source abundances with product below two to their weighted interval. The general matrix-tree and hitting-probability proof is on paper.
