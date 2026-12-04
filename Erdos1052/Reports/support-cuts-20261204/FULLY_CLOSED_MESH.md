# A globally support-closed, exactly dyadically balanced near-perfect sequence

For every fixed $\epsilon>0$ there are even integers $N$ with anchor count $m\to\infty$ satisfying all three properties:
$$
 \operatorname{rad}(p^{v_p(N)}+1)\mid \operatorname{rad}N
 \quad\text{for every }p\mid N,\qquad
 v_2(\sigma^*(N))=v_2(2N),\qquad
 0<2-\sigma^*(N)/N\ll_\epsilon (\log(2+m))^{-1+\epsilon}.
$$
This includes the binary source and all odd repeated-source outputs, hence **all** primitive factors of all these rows are already inside the finite support. The gain over the [previous odd-source-closed mesh](../joint-budgets-20261204/CLOSED_LIMIT.md) is that the binary exponent itself has its output in the support while the 2-adic budget is exact. The examples have odd multiplicity discrepancies, in particular a large excess at 3. No such discrepancy is allowed in a unitary perfect number.

## The binary reservoir

Take $a=3^j$ with $j\to\infty$. Expand the factorization of $2^a+1$ at every distinct odd prime $p$ encountered by adjoining all odd prime factors of $p+1$. Each ordinary edge strictly decreases, so this gives a finite set $U$. Let $h_p=v_2(p+1)$, $H=\sum_U h_p$, $F=\prod_U(1+1/p)$, and $D=\prod_{p\in U}p^{c_p-1}$, counting all incoming numerator multiplicities including the binary source. Normalization gives $2^H D=(2^a+1)F$. By odd-prime LTE, $v_3(2^a+1)=j+1$, whence $D\ge 3^j=a$. Also $F\le(4/3)^H$ gives $H=O(a)$, and the $i$-th smallest odd prime is at least $2i+1$, so $\log F\le\tfrac12\log(2+H)+O(1)$. Thus
$$
 \Delta=a-H\gg\log a,\qquad \log D=O(\Delta).
$$

For fixed $K\ge3$, choose for each $p\in U$ one odd child $q>K$ of $p+1$ if one exists. For each child retain just one edge entering it. The resulting chains are disjoint. The bottom label of each chain is either a prime $p$ with $p+1$ supported on primes $\le K$, or a vertex whose chosen edge was discarded. The latter occur at most $\sum_{q>K}(c_q-1)\le\log D/\log K$ times (the sum is over $q\in U$). Along each chain with bottom $w$, successive labels are at least $1+2^i(w-1)$, bounding its log-abundance by $2/(w-1)$ by telescoping. Its portion above any integer $B\ge3$ therefore costs at most $2/B$. Smooth bottoms at most $B$ number $O_K((1+\log B)^{\pi(K)})$. For smooth bottoms $w>B$ we have $2/(w-1)\le4/(w+1)$ and $\sum_{n>B,\ P^+(n)\le K}1/n\ll_K B^{-1/2}$ by the convergent finite Euler product at $1/2$. Therefore
$$
 \sum_{p\in U,\ p>B}\log(1+1/p)
 \le \frac{2\log D}{B\log K}
    +O_K\!\left(\frac{(1+\log B)^{\pi(K)}}B+B^{-1/2}\right). \tag{1}
$$

## Crossing the exact dyadic budget without breaking closure

For $B\ge2$ retain all labels of $U$ above $B$ as singletons. Include every odd prime $p\le B$ with exponent $t_p=\lfloor\log_p(2B-1)\rfloor$. These rows are all support-closed: their odd targets are at most $(p^{t_p}+1)/2\le B$; rows above $B$ have their original targets in $U$; the binary source keeps all its original roots. Let $H(B)$ be the dyadic supply of these odd rows. We start at $H(2)=H<a+1$. Take the **first** $B$ with $H(B)\ge a+1$; it exists and $B=O(a\log(2a))$ by the prime number theorem, since each odd prime up to $B$ provides a unit. We do not need monotonicity. Now $H(B)-H\le\sum_{3\le p\le B}v_2(p+1)\ll B/\log B$ since an odd exponent has dyadic cost $v_2(p+1)$ and an even exponent cost one. The displayed prime sum is $(2+o(1))\pi(B)$, for example by the [fixed-prime-power progression argument](../small-prime-capacities-20261204/GROWING_MESH_CAPACITIES.md). For the upper bound alone, sum Brun–Titchmarsh at $2^h\le\sqrt B$ and use the elementary residue bound $B/2^h+1$ for the rest. Hence $B\to\infty$, $\log D=O(\Delta)=O(B/\log B)$. First fixing $K$ in (1), then sending $K\to\infty$, gives $\log\prod_{p\in U,p>B}(1+1/p)=o(1/\log B)$ uniformly along these crossings.

Each upward jump of $H(B)$ from the preceding integer is $O(\log B)$. The prime $B$ itself can enter with exponent one, and the cutoff from $2B-3$ to $2B-1$ can cross at most one **odd** perfect power of a prime at exponent at least two. Both costs are $O(\log B)$. Thus $s=H(B)-(a+1)$ is a nonnegative integer $O(\log B)$. For $p\equiv3\pmod8$ in $B^{1/3}<p<(3B/2)^{1/3}$ the exponent is exactly three. Changing it to two lowers the dyadic supply by exactly one and keeps all outputs in the same support. The fixed-progression prime number theorem gives $\gg B^{1/3}/\log B$ choices. Change exactly $s$ such exponents, thereby preserving the prescribed binary exponent and achieving exact dyadic balance. The total change of log-abundance is $O((\log B)B^{-2/3})$.

Writing $A=\sigma^*(N)/N$, the [odd mesh asymptotic](../joint-budgets-20261204/CLOSED_LIMIT.md), the bound $B=O(a\log(2a))$ for the binary correction, and (1) imply for this fully closed configuration
$$
       \log(2/A)=(\log2+o(1))/\log B.
$$
In particular the untuned model already tends to two **strictly from below**. All odd primes up to $\sqrt{2B-1}$ are repeated, apart from any at cutoffs changed from squares below, so the number of anchors diverges. The immutable singleton primes between $\sqrt{2B}$ and $B$ congruent to $2\bmod3$ alone yield $\gg B/\log B$ copies at 3, against a target $t_3=O(\log B)$.

## Tuning abundance at zero dyadic cost

All further choices use $p\equiv1\pmod4$: $v_2(p^t+1)=1$ for **all** positive $t$. Target the full ratio $T=2-1/B$. At the first stage use $\sqrt B/8<p<\sqrt B$ with initial exponent two for large $B$. Demotion to one gives a log increment $\log((1+1/p)/(1+1/p^2))=1/p+O(p^{-2})$. By the fixed-progression prime number theorem and partial summation their total log increment is $(\log 8+o(1))/\log B$, exceeding the required $(\log2+o(1))/\log B$. Every increment is $O(B^{-1/2})$. Stop just before crossing $T$, or at equality. The remaining gap to $T$ is $O(B^{-1/2})$.

For each fixed $k=3,\ldots,K_0$, use primes $p\equiv1\pmod4$ in $((B/2)^{1/k},B^{1/k})$. Their initial exponent is $k$ and these bands are pairwise disjoint for large $B$. Each demotion to $k-1$ gives a log increment $\asymp_k B^{-1+1/k}$, and there are $\asymp_k B^{1/k}/\log B$ choices. Their total gain dominates the previous gap $O(B^{-1+1/(k-1)})$, since $2/k>1/(k-1)$. Thus the remaining gap is $O_{K_0}(B^{-1+1/K_0})$. All demotions leave the support and exact dyadic balance intact. Infinitely many unmodified repeated primes (for instance the primes at most $B^{1/(2K_0)}$ as $B$ grows) imply $m\to\infty$. Also $m\le a+1$, and $\log a\ll\Delta\ll B/\log B$. Taking $K_0>1/\epsilon$ proves the claimed rate in terms of $m$; the stronger tunable bound in terms of the cutoff $B$ is $O_\epsilon(B^{-1+\epsilon})$.

The construction violates multiplicities, so it shows precisely why set containment of all primitive outputs and closeness of abundance do not suffice. It does not rule out a proof using complete odd capacities or the exact abundance equality.

## Finite exact replays

[Verifier](verify_fully_closed_mesh.py) · [binary factors and primality certificates](fully_closed_factors.json) · [output](FULLY_CLOSED_LOG.txt). The source factors were located from the [Cunningham data](https://github.com/postvakje/Reformatted-Cunningham-Project-tables) and exact factorizations, then checked by integer multiplication and prime certificates (Pocklington and the elliptic criterion in the [prior verifier](../joint-budgets-20261204/verify_joint_grid.py)). For $a=9,27,81,243,729$ the first crossings are $B=13,37,149,571,2141$ and the final anchor counts are $4,11,39,114,341$. The surplus at 3 is respectively $3,8,26,92,279$. At $a=243$ a preasymptotic alternative to the narrow cube interval promotes a single $3\bmod8$ singleton to exponent two after checking that the full output of that square is already supported. The finite refinements test every modified row directly. All five known solutions were also replayed with their actual exponents and have zero surplus. These sample sizes and deficiencies do not estimate any threshold in the asymptotic theorem.

[Lean arithmetic](MeshRepair.lean) proves the exact cube-to-square dyadic-cost switch, invariance at bases $1\bmod4$, the demotion numerator identity, and a concrete support-closure/dyadic/abundancy certificate at $a=9$. [Lean 4.33.1 kernel log](MESH_REPAIR_KERNEL.txt). The infinite argument is a paper proof. [Reverse supply cuts](TOP_BAND.md) show that the growing sequence has a supplied largest prime, while almost every prime up to $B$ receives zero copies.
