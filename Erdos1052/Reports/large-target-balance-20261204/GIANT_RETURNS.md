# The aggregate cost of returning from the giant singleton band

For an exact unitary perfect \(N\), use the binary and all odd repeated bases as primary sources. Write \(a=v_2(N)\) and \(t_b=v_b(N)\). Stop each primary forest upon reaching 2 or any odd repeated base; expand a singleton once. A singleton has exactly one incoming copy. Following these parents backwards strictly increases the labels until a primary row is reached, so the sets of singleton vertices of the primary forests are disjoint. For \(Q>2\) let
\[
    s_b(Q)=\sum_{\substack{v\text{ singleton in the forest of }b\\v>Q}}v_b(v+1).
\]
This counts what returns specifically to its own source, after arbitrarily many singleton steps. Ordinary parents from another tree, small parents, and direct supplies between repeated bases are separate.

Let \(H\) be the primary sources with \(t_b\ge T\), and \(h=|H|>0\). Then
\[
 \boxed{\quad
   \sum_{b\in H} b^{s_b(Q)-t_b}
          \ \le\ \frac{32(a+1)}{Q-1}+h\,2^{-T} . \quad}                  \tag{1}
\]
In particular the logarithmic deficits have average at least
\[
  \frac1h\sum_{b\in H}(t_b-s_b(Q))\log b
    \ \ge\ \log\!\frac{h}{32(a+1)/(Q-1)+h2^{-T}}.                       \tag{2}
\]
If \(T=\max t_b\to\infty\) and \(Q=2T\exp(\kappa f(2T))\), every maximizer must have \((t_b-s_b(Q))\log b\ge\kappa f(2T)-O(1)\), uniformly including the binary source. In this maximal-exponent regime \(h\le a+2\le T+2\), so even the exponentially small remainder in (1) tends to zero. The missing quantity must be supplied via small nodes or different sources; for \(b=2\) the actual column needs \(a+1\) copies and its deficit is larger by one. This is a cross-source or scale deficit. The one-step leakage below \(Q\) can still be zero on a binary row.

**Elementary proof.** In the forest of \(b\) pick all singleton \(v>Q\) that supply \(b\). If the selection is empty its summand is \(b^{-t_b}\). Otherwise put \(J=b^{s_b(Q)}\ge2\), and let \(A\) be the union of all paths from the selected vertices up to their source roots. Erase the subtraction of 1 at vertices of \(A\). This replaces the source product by
\[
                 (b^{t_b}+1)\prod_{v\in A}(1+1/v)=CJ
\]
for a positive integer \(C\): cancellation at every internal edge leaves the product of multipliers on \(A\), including all selected copies of \(b\). The left side strictly exceeds \(b^{t_b}+1\). If \(s_b\le t_b\), then \(C-(b^{t_b}+1)/J\ge1-1/J\ge1/2\). The only other case is \(b=2\), \(s_b=t_b+1\), where the gap is at least \(1/4\). Hence
\[
 \frac{J}{4(b^{t_b}+1)}
 \le \prod_{v\in A}(1+1/v)-1\le 2\sum_{v\in A}\frac1v
 \le 4\sum_{\rm selected\ } \frac1{v-1}.
\]
Here the full abundance bounds the product by 2. Above a selected \(v\) the \(j\)-th ancestor has label at least \(1+2^j(v-1)\); overcounting shared ancestors can only increase the last sum. Since \(b^{t_b}+1\le2b^{t_b}\), sum these estimates across source forests. There are at most \(a+1\) odd bases in total by the dyadic valuation budget, giving (1). Formula (2) follows by the arithmetic–geometric mean inequality. The same argument for one source alone at \(Q=(b^{t_b})^\theta,\ 0<\theta<1\), shows that the return from nodes above that scale is at most \((1-\theta)t_b+O(\log(2+a)/\log b)\). Larger cuts can give a positive fractional loss; the established Stewart lower bound is at a much lower, subexponential scale.

**Dispersion of high self-payments.** The same exact identity gives a second-moment corollary. Let \(w_1\ge w_2\ge\cdots\) be the positive self-payments at singleton vertices of the forest of \(b\), padded with zeros. For a nonempty selection of the first \(j\) positive entries, \(v-1\ge b^{w_j}/2\) at each selected label. The preceding proof gives
\[
      \sum_{i=1}^j w_i+w_j\le t_b+\log_b(64j).
\]
Induction bounds the partial sums by \((1-2^{-j})(t_b+\log_b(64j))\), also when padded, since the bound increases. Along any sequence \(t_b\to\infty\) the base may vary. Diagonal extraction gives limits \(x_i\) of \(w_i/t_b\) with \(\sum_{i\le j}x_i\le1-2^{-j}\). Thus they are weakly majorized by \((2^{-i})_{i\ge1}\). For any fixed \(\gamma>1\),
\[
              \limsup_{t_b\to\infty}\sum_i(w_i/t_b)^\gamma
                 \ \le\ (2^\gamma-1)^{-1}.                               \tag{3}
\]
For clarity, on each initial segment weak majorization implies the power-sum bound by integrating the positive-part inequality \(\sum_{i\le k}(x_i-y)_+=\max_{0\le j\le k}(\sum_{i\le j}x_i-jy)\) against \(\gamma(\gamma-1)y^{\gamma-2}\,dy\). The tail is uniformly \(O_\gamma(k^{1-\gamma})\), since \(\sum w_i/t_b\le1+1/t_b\) and \(w_{k+1}/t_b\le(1+1/t_b)/(k+1)\). In particular a single forest cannot put more than \(1/3+o(1)\) of squared normalized payments into its own column, even with arbitrarily many singleton descendants. This does not assert that the total normalized first moment is bounded below one.

[Primary forest definitions and unconditional foreign-input cost](MASS_CUTS.md)・[Exact finite checks](verify_giant_returns.py).


## Inflow to a set after cancellation of every internal transfer

This estimate includes mutual transfers between distinct hubs. For any nonempty set of bases \(D\) in a true solution, let \(E(D)\) be the product of all factors supplied by rows outside \(D\) to columns in \(D\), with their full multiplicities. Define \(O(D)\) by reversing inside and outside. The exact valuation balances give
\[
   1<F(D)=\prod_{p\in D}(1+p^{-t_p})
       =2^{\mathbf1_{2\in D}}O(D)/E(D)\le2 .
\]
In fact, cancel the internal product from the rows and columns indexed by \(D\); the column of 2 contains one extra copy. The numerator in \(F(D)-1\) is a positive integer, whether or not the fraction has been reduced. Since \(x-1\le2\log x\) on \([1,2]\),
\[
          \frac1{E(D)}\le F(D)-1\le 2\sum_{p\in D}p^{-t_p}.                 \tag{4}
\]
Consequently for **any disjoint nonempty sets** \(D_i\) inside
\(D_* = \{p:t_p\ge T\text{ or }p>Q\}\),
\[
   \sum_i E(D_i)^{-1}
       \le 2\bigl(h_*2^{-T}+(a+2)/Q\bigr),\quad h_*=\#\{p:t_p\ge T\}.  \tag{5}
\]
There are at most \(a+2\) prime bases, including 2. For the single set \(D_*\) its only outside suppliers have **both** exponent below \(T\) and base at most \(Q\). In particular if \(T=\max_p t_p\to\infty\), \(Q=2T\exp(\kappa f(2T))\), then
\[
     \log E(D_*)\ge\kappa f(2T)-O(1).
\]
If the outside is empty then \(E(D_*)=1\), and (5) rules it out eventually. This argument allows arbitrary internal multiplicities and cycles. It lower-bounds external input to the union of bands; the input need not land in the prime band alone.

One may take each \(D_i\) to consist of a disjoint group of high primary bases and all their own singleton descendants exceeding \(Q\). No external row supplies any of these singleton vertices: its unique parent is the origin or a larger singleton on the same path. Thus all external input for these sets lands in **the high primary columns themselves**, and for any partition of the high primary bases the right-hand side in (5) becomes \(2(h2^{-T}+(a+1)/Q)\). In particular mutual recycling among all maximal-exponent hubs does not remove the lower bound on fresh input to their columns. The size of this bound is sublinear in the maximal exponent. Converting it to a uniform bound for that exponent would require a further constraint on the outside suppliers.
