# An explicit size cap for every odd subconfiguration in terms of its external input

Let \(N\) be exact, and \(U\) any nonempty subset of its **odd** prime support. Define the incoming and outgoing integer products on its boundary by
\[
 E=\prod_{q\in U}q^{\sum_{p\notin U}v_q(p^{t_p}+1)},\qquad
 O=\prod_{r\notin U}r^{\sum_{p\in U}v_r(p^{t_p}+1)} ,
\]
where all row and target primes in these sums are in the support. Then \(E,O\) are coprime. If \(n=|U|\) and \(x_1\le\cdots\le x_n\) are its primary powers \(p^{t_p}\), then
\[
2^{n-1}<E,\quad
 x_j\le2(n-j+1)E\prod_{i<j}(x_i+1),\qquad
 \boxed{\ \sum_{i=1}^n\log x_i<2E\log\big(3E(1+\log_2 E)\big).\ }        \tag{1}
\]
Thus bounded total input implies an effective finite list of odd subconfigurations, uniformly in the primes themselves, the number of rows, and the rest of \(N\). In particular at a gap among the sorted primary powers the incoming **log** mass satisfies
\[
 \log E\ge\log x_j-\sum_{i<j}\log(x_i+1)-\log(2(n-j+1)).
\]

Indeed exact odd valuations cancel every internal contribution to give
\[
  1<\prod_{i=1}^n(1+1/x_i)=O/E<2 .
\]
The right inequality holds since the full product is two and at least the dyadic row is omitted. All \(n\) rows send at least one 2 outside, hence \(2^n\le O<2E\). The tail beginning at \(j\) is a rational strictly larger than one of denominator at most \(D_j=E\prod_{i<j}(x_i+1)\). Therefore its logarithm is at least \(\log(1+1/D_j)\ge1/(2D_j)\) and at most \((n-j+1)/x_j\). It follows that \(D_{j+1}\le3nD_j^2\), or \(3nD_j\le(3nE)^{2^{j-1}}\). Summing \(\log x_j\le2^{j-1}\log(3nE)\) and using \(2^n<2E\) proves (1). The finite rational gap estimate is the elementary ordered-factor argument; here its denominator is the *actual external input after cancellation*, with no need to bound the total number of factors in advance.

**All returns through singleton rows, in a cluster of any number of repeated bases.** Choose a nonempty subset \(J\) of the odd repeated bases. Adjoin to it *all* the singleton forests owned by these bases as in [MASS_CUTS](MASS_CUTS.md). Into this union \(U\) no outside row can supply a singleton, because each such singleton already receives its unique copy from its forest or its owner. Consequently
\[
 E=\prod_{r\in J}r^{\,t_r-\sum_{b\in J}m_{br}},
\]
which counts only external primary-source forests supplying repeated primes in \(J\). In this identity the exponent represents raw incoming copies from outside \(U\), equivalently potentially deep paths from source forests not owned by \(J\). All returns *between* different members of \(J\) have been removed. Even arbitrary circular trade among these bases cannot support unbounded total block mass with bounded external log input. In terms of \(L=\sum_{p\in U}t_p\log p\to\infty\), (1) forces \(\log E\ge\log L-\log\log L-O(1)\). For the whole high-prime band \(U=\{q>Q:q\mid N\}\), the same upper bound uses only the outside supply arriving directly from bases at most \(Q\). It is a bound exponential in the boundary log mass (up to a polynomial factor), so by itself cannot contradict a rowwise \(1-o(1)\) lower bound.

For example, for \(N=90\) and the cluster owned by \(3^2\), its singleton forest contains 5 and its sole external input is \(3\) from the binary source. For Wall's number the cluster owned by \(5^4\) has three singleton descendants and external input \(5^3\). Exhaustive controls over all odd support subsets in the five examples are in [the integer replay](verify_mass_cuts.py).

