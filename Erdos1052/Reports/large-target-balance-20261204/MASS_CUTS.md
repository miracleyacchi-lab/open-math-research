# Contracted capacity at large targets and compulsory non-self supply

Let \(N\) be genuinely unitary perfect, \(a=v_2(N)\), \(t_p=v_p(N)\). Its primary row at \(p\) is \(y_p=p^{t_p}+1\). An odd singleton has \(t_q=1\), so its incoming row and copy are unique.

## Beyond every one-child path, for an arbitrary side set

Fix \(1\le Z<Q\), \(Q\ge2\), and any set \(D\) of primes in the support containing 2 and contained in \([2,Q]\). For a set \(I\) of sources consisting of the dyadic source and/or repeated odd sources, denote by \(L_I(Q)\) the log mass of the outputs \(q>Q\) of those rows, counted with full valuations. An odd prime \(z\notin D\) is a stopping vertex when it is repeated, or when it is a singleton whose row \(z+1\) has at least **two prime-factor occurrences outside \(D\)**, with multiplicities. Put \(B_D=\sum_{r\in D}(t_r+\mathbf1_{r=2})\log r\). Then
\[
 \boxed{\quad L_I(Q)\ \le\!
   \sum_{\substack{z>Z\\z\ \rm stopping}} t_z\log z
   +\frac{\log Q}{\log(Q/Z)}B_D .\quad}                                      \tag{1}
\]
One may replace \(B_D\) here by the actual log product of \(D\)-factors in the singleton rows visited and expanded in the proof.

**Proof.** Start one path per received copy at a \(q>Q\) from \(I\). At a singleton \(v\) with exactly one outside occurrence \(w\) in \(v+1\), move to \(w\). With no outside occurrence put \(w=1\) and end. Otherwise end at the current prime. Singleton chains strictly descend and are disjoint up to endpoints. A selected start comes from \(I\), whereas continued arrivals come from singleton rows. Two distinct visits to a singleton would give two incoming copies, unless they shared the preceding visit; follow backwards to rule this out. Every prime endpoint therefore uses a different actual incoming occurrence, so endpoints at \(z\) fit its capacity \(t_z\). For each expanded row \(v+1=d_vw\), all prime factors of \(d_v\) belong to \(D\), and \(\log(v/w)\le\log d_v\). For a path from \(q>Q\) ending at \(z\) (possibly 1), write \(\delta=\log(q/z)\). The sum of these losses is at most \(B_D\). When \(z>Z\), charge \(\log q=\log z+\delta\). When \(z\le Z\), charge \(\log q\le[\log Q/\log(Q/Z)]\delta\). This proves (1).

Apply the [whole-row theorem](../support-cuts-20261204/ORDER_MASS.md) with \(I=\{p:t_p\ge T\}\), \(Q=2T\exp(\kappa\log(2T)/\log\log(2T))\). For fixed \(\alpha\in(0,1)\) and \(D=\{2\}\), \(Z=Q^\alpha\), the extra term is at most \((a+1)\log2/(1-\alpha)\). Hence on any sequence with \(T\to\infty\) and \(a/M_{\ge T}\to0\), at least \((1-o(1))M_{\ge T}\) must occur at *repeated primes or singleton forks* above \(Q^\alpha\). This deletes all long single-child paths with arbitrary dyadic multiplier. Genuine singleton forks can still absorb mass. The [older order cut](../support-cuts-20261204/ANCHOR_ORDER.md) counts packets ending at anchors of regular runs with multiplier exactly 2.

## Non-self supply required by every odd repeated source

Partition the odd singletons according to the source (2 or an odd repeated base) met when following their unique parents backwards. Backward singleton-to-singleton steps strictly increase the label. For an odd repeated \(b\), let \(F_b\) be the resulting singleton forest, stopping edges at 2 or at *any* repeated prime. Put \(n=|F_b|\). Let \(m_{br}\) count all copies of repeated \(r\) from \(y_b\) and the rows of \(F_b\); define \(h_b\) analogously for 2. Thus \(d_b=t_b-m_{bb}\) is exactly the number of copies other source forests must provide at \(b\), after an arbitrary number of singleton steps. Uniformly for every actual solution, every such \(b\), and arbitrary other repeated primes,
\[
 d_b\ge1,\qquad t_b < 3d_b b^{d_b},\qquad
 d_b\log b > W_0(t_b\log b/3),                                             \tag{2}
\]
where \(W_0\) inverts \(x\mapsto xe^x\) for positive \(x\). At high repeated bases the total inter-source log mass is therefore at least \(\sum_b(\log t_b-\log\log t_b-O(1))\). Contributions from other chosen sources are inter-source but may stay *inside the collection*.

**Proof.** Put \(C_b=\prod_{r\ne b,\ r\ \rm odd\,repeated}r^{m_{br}}\) and \(A_b=(1+b^{-t_b})\prod_{q\in F_b}(1+1/q)\). This is a proper subproduct of the full abundance 2, omitting the binary source, hence \(1<A_b<2\). Cancelling all forest labels gives
\[
 b^{d_b}=2^{h_b}C_b/A_b,\qquad h_b\ge n+1,\qquad
 2^n < b^{d_b},\quad 2^{h_b}C_b<2b^{d_b}.
\]
Write the exact expression for \(y_b\) as a product with even leading factor at the source and subtraction of one at each singleton. If \(w_q=v_b(q+1)\) then \(m_{bb}=\sum_{q\in F_b}w_q\). For any positive observed charge \(u\), replace the factor \(b^{w_q}\) by zero wherever \(w_q\ge u\), using signed integer arithmetic. The resulting source \(y_u\) is even, hence \(y_u-1\ne0\), while \(y_u\equiv b^{t_b}+1\equiv1\bmod b^u\) since \(w_q\le t_b\). By upward multiplication,
\[
 b^u\le |y_u-1|\le 2(3/2)^n\, 2^{h_b} C_b\,
             b^{\sum_{w_q<u}w_q}.
\]
Indeed each retained node has prefactor at least two from its dyadic factor, and is bounded by \(3/2\) times the product of its uncut factors and child majorants of size at least one. A cut node equals \(-1\) and satisfies this upper bound after replacing its cut power by one. The final distance to 1 costs at most two. As \(\log_3 4+\log_2 3<3\), it follows that \(u<3d_b+\sum_{w_q<u}w_q\). Ordering the \(s\le n\) positive charges increasingly gives \(m_{bb}\le3d_b(2^s-1)\), also for \(s=0\), proving (2). It adapts the [single-source truncation for 5](../supply-and-anchors-20261204/EVEN_SUPPLY.md) to moving odd bases and arbitrary other repeated primes via the genuine global forest.

This leakage measures copies sourced elsewhere, not copies lost by sharing a recipient. At a repeated target \(r\), \(\sum_p v_r(y_p)\log r=t_r\log r\) even with several parents. A logarithmic compulsory inter-source cost can coexist with an asymptotically full *immediate* outgoing mass. [Arithmetic controls](verify_mass_cuts.py).
