# Uniform dispersion of self-returns through arbitrary singleton forests

Let \(b\) be the binary base or an odd repeated base of an exact unitary perfect number, \(t=v_b(N)\). Start from \(b^t+1\), expand *all* its odd-singleton descendants by their actual rows, stop an edge at 2 or a repeated base. Each singleton has one incoming occurrence and a smaller odd singleton child, so no vertex is repeated. For a nonempty selection \(S\) of \(k\) distinct singleton descendants with \(w_p=v_b(p+1)>0\), let \(W=\sum_{p\in S}w_p\), \(u=\min_{p\in S}w_p\). Unconditionally, including for **moving** \(b,k\),
\[
 \boxed{\ b^W < 16(b^t+1)\sum_{p\in S}\frac1{p-1}\ },\qquad
             W+u\le t+\log_b(64k).                                      \tag{1}
\]
For the \(k\) largest self-return charges, in decreasing order with repetitions, this yields
\[
 W_k\le(1-2^{-k})(t+\log_b(64k)).                                      \tag{2}
\]
The same upper bound holds for any \(k\) positions. If \(b>64k\), the integer bound \(W+u\le t\) and (2) without its logarithmic error hold exactly. For fixed \(k\), no congruence classes, bounds on foreign prime bases, finite support size assumptions, or Diophantine approximation theorems are needed. For \(b\) odd with at most \(k\) positive self-return rows, (2) forces other primary-source forests to supply at least \(2^{-k}t-O(\log(64k)/\log b)\) copies, across arbitrarily many intermediate singletons. With \(b=2\) its target column is \(a+1\), and (2) bounds the part of it supplied by the binary source's own chosen singleton rows. For H2 this applies on either source (self \(5\)-charge on the five side or self \(2\)-charge on the binary side), even when the complementary source factor has no prescribed prime divisor.

**The integer above the exact quotient.** Let \(V\) consist of the marked vertices and all their singleton ancestors up to their binary or repeated source. Expand exactly these rows; every other child stays at its *actual integer label*. At each expanded row \(v\), erase the subtraction of one, replacing the factor \(v\) by \(v+1\) and propagating multiplicatively. The resulting integer \(G\) satisfies
\[
                 G=(b^t+1)\prod_{v\in V}(1+1/v).
\]
This follows by the exact cancellation of one copy of each expanded prime in the forest. The expanded multipliers contain the \(k\) disjoint marked factors \(b^{w_p}\). Thus \(C=G/b^W\) is an integer strictly larger than \((b^t+1)/b^W\). Exact target capacities give \(W\le t\) for odd \(b\) and \(W\le t+1\) for \(b=2\). If \(W\le t\), the quotient is the integer \(b^{t-W}\) plus \(b^{-W}\), giving a gap at least \(1/2\). In the remaining binary case it is \(1/2+2^{-t-1}\le3/4\), giving a gap at least \(1/4\). Thus
\[
  b^W/4\ \le\ (b^t+1)\left(\prod_{v\in V}(1+1/v)-1\right).
\]
Perfection bounds the product by 2, and \(x-1\le2\log x\) for \(1\le x\le2\). A prime ancestor \(j\) singleton steps above \(p\) has label at least \(1+2^j(p-1)\); this uses only the necessary dyadic factor at each row. Summing the geometric tail gives \(\sum_{v\in V}1/v<2\sum_{p\in S}1/(p-1)\), even when the paths share ancestors. This proves the first part of (1). Since \(p\ge3\), \(b^{w_p}\mid p+1\) implies \(p-1\ge b^{w_p}/2\), and \(b^t+1\le2b^t\). This proves the second part. With \(R_j=t-W_j,\ R_0=t\), applying (1) to the first \(j\) terms gives \(2R_j\ge R_{j-1}-\log_b(64j)\). Induction proves (2). If the number of positive positions is smaller than the specified budget \(k\), apply the result with their actual number; zeros can be included in (2) by monotonicity.

**Sharp integer half bound for one site.** For every odd repeated \(b\) and every singleton descendant \(p\), \(2v_b(p+1)\le t\) without a threshold. For the binary source and \(a\ge3\), \(2v_2(p+1)\le a+1\). To see this keep only the path above \(p\), including siblings at their actual values. Its source is \(b^t+1=C(\alpha p-\beta)\), where \(C\ge1\), \(0\le\beta<\alpha\) are integers (compose steps \(z\mapsto mz-1,\ m\ge2\), and multiply the other roots into \(C\)). When \(0<w=v_b(p+1)\le t\), we have \(b^w\mid C(\alpha+\beta)+1\le2C\alpha\) and \(C\alpha(p-1)<b^t+1\). For odd \(b\), \(p+1\) is divisible by \(2b^w\). Consequently \(b^{2w}-b^w<b^t+1\), which forces \(t\ge2w\) since \(b\ge3\). If \(b=2\) then \(2^w(2^w-2)<2^{a+1}+2\), forcing \(2w\le a+1\) for \(w\ge3\); the smaller \(w\)'s follow from \(a\ge3\). If \(w>a\), this single vertex supplies all \(a+1\) dyadic copies, so it is the only odd vertex. Then \(p=2^a+1\), \(p+1=2^{a+1}\), and \(a=1\). Thus no such exceptional step was missed.

The denominator gap uses only *self* prime powers \(b^{w_p}\); it need not hold for a mixed product of different primes. Inter-source supply need not land at a small target in other rows' immediate outputs. The [general all-ranks self-deficit](MASS_CUTS.md) and [cluster inequality](CLUSTER_INPUT.md) apply irrespective of how many sites are charged. [Exact arithmetic replay](verify_self_dispersion.py).
