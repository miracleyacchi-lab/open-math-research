# A parent-only upper bound for the total mass above the same threshold

Write \(t_p=v_p(N)\) for an exact unitary perfect integer, let \(Q\ge2\) be real, and let \(I_Q=\prod_{q\mid N,\ q>Q}q^{t_q}\). For a set \(A\) of primary source bases define \(R_p(Q)=\prod_{q>Q}q^{v_q(p^{t_p}+1)}\), \(L_p(Q)=(p^{t_p}+1)/R_p(Q)\). Then for any partition of all sources into \(A,B\) the exact cut is
\[
 I_Q\prod_{p\in A}L_p(Q)=
 \prod_{p\in A}(p^{t_p}+1)\prod_{p\in B}R_p(Q).
\]
This is multiplication of the incoming valuations at every odd target. When two rows feed the same \(q\), their multiplicities **add**. For example \(N=90\) has two copies at 3, one from \(2+1\) and one from \(5+1\). This cut by itself provides no extra discount at a merged large target. [Kernel-checked transpose and cut](CapacityCut.lean).

## Removing all intermediate singleton parents

Let \(D\) be the binary base and all repeated odd bases. For \(r>Q\) define
\[
 G_Q(r)=\prod_{j\ge0:\ \lfloor1+(r-1)2^{-j}\rfloor>Q}
       \big\lfloor 1+(r-1)2^{-j}\big\rfloor ,
 \qquad G_Q(r)=1\quad(1\le r\le Q).
\]
This product is nondecreasing in \(r\). The following are **upper bounds on exactly the quantity on the left of the order-mass lower bound**, not on a different set of receivers:
\[
 \begin{aligned}
 \log I_Q
 &\le\sum_{p\in D}\sum_{r>Q}v_r(p^{t_p}+1)\,
 \begin{cases}\log G_Q(r),&t_r=1,\\ \log r,&t_r>1,\end{cases}\\
 \log I_Q&\le\sum_{p\in D}\log G_Q(R_p(Q)).
 \end{aligned}                                                     \tag{1}
\]
Either bound may be split further at any parent exponent \(T'\). The second bound also holds replacing \(R_p(Q)\) by the odd part of \(p^{t_p}+1\), or by the row itself. For \(Q<r\le 2Q-1\), \(G_Q(r)=r\). No singleton in this band relays to another target above \(Q\).

**Proof.** Start a separate tree from each individual above-\(Q\) occurrence from the rows \(p\in D\). At an odd singleton vertex \(u\), expand every above-\(Q\) odd prime occurrence in \(u+1\), including multiplicities. At a repeated vertex stop. A singleton target has exactly one parent and that parent delivers exactly one copy. Its parent is in \(D\) or is another, strictly larger, singleton. Every receiving occurrence is therefore in exactly one of the trees, including copies of repeated targets arriving from different trees. The product of all labels, counted over all positions, is \(I_Q\).

At any frontier let the parent labels be \(v_i\) and let \(c_i\) be the product of their selected child labels. Empty products equal 1. For all vertices \(2c_i\le v_i+1\); this includes a stopped repeated vertex. Since \((x+1)(y+1)\le2(xy+1)\) for \(x,y\ge1\), the products \(Y_j\) of labels at consecutive depths obey \(2Y_{j+1}\le Y_j+1\), including an empty level. Induction gives \(2^j(Y_j-1)\le Y_0-1\). A nonempty level has \(Y_j>Q\). Thus the mass of an entire tree from \(r\) is at most \(\log G_Q(r)\). The same argument starts with the whole multi-root frontier delivered by one primary row, whose product is \(R_p(Q)\). This gives both displayed inequalities. The frontier and dyadic-depth steps have standalone Lean proofs.

## Exact refinement for loss of branching and even cofactors

There is an integer defect \(d_j=Y_j+1-2Y_{j+1}\ge0\) in each level. For an individual tree the **exact** relation is
\[
       2^j(Y_j-1)+\sum_{i<j}2^i d_i=r-1 .
\]
Hence a split or a large local cofactor early in the tree strictly reduces the available product at every subsequent level. If \(j\) has at least two vertices of labels \(x,y\), its defect is positive, since \((x+1)(y+1)<2(xy+1)\). In fact, for a frontier of \(s\ge2\) vertices, \(Y_{j+1}\le Y_j((1+1/Q)/2)^s\). If there is one singleton \(v\) and \(v+1=2^h A\,Y_{j+1}\), with \(A\) its omitted odd part, then \(d_j=(2^h A-2)Y_{j+1}\). This identifies exactly which missing factors improve the estimate. Long pure chains \(v+1=2v'\) attain equality at their internal steps.

The bounds allow deep chains. In the general weighted cut, the exact large-target supply from the high-index rows by itself may approach their entire initial mass; low parents add nonnegative supply. Thus (1) and the [order-mass inequality](../support-cuts-20261204/ORDER_MASS.md) need not contradict each other. No uniform bound on exponents or anchors follows yet.

## A loss identity in each moving dyadic band

Write \(D_Q=\sum_{p\in D}\log R_p(Q)\) for the *incoming* log mass from the binary and repeated rows together. No input from a singleton \(p\le 2Q-1\) can reach a target above \(Q\). Cancelling every high singleton's own receiver mass against its onward supply gives the exact identity
\[
 D_Q=\sum_{\substack{q>Q\\t_q>1}} t_q\log q
    +\sum_{\substack{Q<q\le 2Q-1\\t_q=1}}\log q
    +\sum_{\substack{q>2Q-1\\t_q=1}}\log\frac{q}{R_q(Q)} .
\]
Each summand in the final sum is at least
\(v_2(q+1)\log2-\log(1+1/q)>0\). Thus the *same* repeated-source log budget pays all high repeated capacities, the complete singleton mass in the first dyadic band, and a positive cost for each still larger singleton simultaneously. Within the last sum \(\log(q/R_q(Q))=\log L_q(Q)-\log(1+1/q)\); none of the interior singleton-to-singleton traffic is charged twice. Unlike a per-edge fractional-leakage assertion, this identity holds for every real \(Q\ge2\), independently of order distributions. A single very large prime can still relay almost all its logarithm while paying only about \(\log 2\). The integer replay checks the denominator-cleared identity at every tested cutoff.

## An overshoot-moment upper bound with a credit for repeated targets

For a directly computed real upper bound fix \(L=\log Q\), \(c=\log((2Q-1)/Q)>0\), and \(x_q=\log q\). Put
\[
 F(x)=\begin{cases}
 x+(x-L)(x+L-c)/(2c),&x>L,\\
 0,&0\le x\le L.
 \end{cases}
\]
For every exact solution,
\[
 \boxed{\quad
 \log I_Q+
 \sum_{\substack{q>Q\\t_q>1}}t_q\,[F(x_q)-x_q]
 \ \le\ \sum_{p\in D}\sum_{r>Q}v_r(p^{t_p}+1) F(x_r).
 \quad}                                                           \tag{2}
\]
On the right only directly received log sizes and their overshoots beyond \(\log Q\) appear. A repeated target cannot claim the quadratic allowance a second time as a singleton. In particular if almost all the large factors of the primary rows lie near \(Q\), the additional allowed mass is correspondingly reduced.

The function is nondecreasing and superadditive on the nonnegative reals. For \(x,y>L\) its gain under addition is \(xy/c+L(L-c)/(2c)\ge0\); the other cases follow by monotonicity. Its finite difference satisfies \(F(x)-F(x-c)=x\) when \(x>L+c\); for \(L<x\le L+c\) the difference is at least \(x\). For a singleton \(q\) with any child above \(Q\), \(q>2Q-1\), whence the sum of the logs of its large children (with multiplicities) is at most \(\log((q+1)/2)\le x_q-c\). Superadditivity shows that \(F(x_q)\) exceeds its total outgoing \(F\)-weight by at least \(x_q\). High singletons without such children satisfy the same bound since \(F(x_q)\ge x_q\). Sum this inequality, add all repeated sources, and use exact incoming valuations at all targets \(q>Q\) to obtain (2). This real-valued estimate is a paper proof.

## Connectivity

Every exact support graph is strongly connected. Each odd row has an edge to 2. If the nonempty set \(V\) of vertices unreachable from 2 existed, all its incoming multiplicities would be supplied internally. Dividing its source product by \(\prod_{q\in V}q^{t_q}\) would then give a positive integer. This ratio equals \(\prod_{q\in V}(1+q^{-t_q})\) and lies strictly between 1 and 2 since the omitted factor from 2 is strictly greater than 1. The same argument shows that no nonempty set of odd targets is closed to **incoming** edges. This does not by itself control the depth from 2.

[Integer replay for the full five controls](verify_frontier_cut.py) · [Finite verification output](FRONTIER_CONTROLS.txt) · [Lean 4.33.1 kernel log](CAPACITY_CUT_KERNEL.txt).

