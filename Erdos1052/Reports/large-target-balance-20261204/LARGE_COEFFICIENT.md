# A necessary cost outside any prescribed finite set of primes

Let \(S\) be a fixed finite set of primes containing 2 and 5. For a nonzero integer \(u\) let \(u^{[S]}\) be the positive part of \(|u|\) supported outside \(S\), counting all multiplicities. Fix \(n\). Consider **any** equation of signed, nonzero integers
\[
                       u_1+\cdots+u_n=0
\]
with precisely two odd summands \(u_i,u_j\). Put \(e=|v_5(u_i)-v_5(u_j)|\). For every \(\epsilon>0\), uniformly for all such equations of at most \(n\) terms and sufficiently large \(e=e(n,S,\epsilon)\) in the sense \(e\ge e_0(n,S,\epsilon)\), one must have
\[
                 \prod_i u_i^{[S]}\ \ge\ 5^{(1-\epsilon)e}.                 \tag{1}
\]
No upper bound on the individual integers, on their 2- or 5-adic valuations or on their total height is imposed. More generally 2 can be replaced in the oddness test by a fixed prime \(r\) (exactly two terms are units there), and 5 in the gap by a different fixed prime \(\ell\in S\), with \(\ell\) in the exponential bound. The threshold proved here is qualitative.

**Proof.** Suppose (1) fails on an infinite sequence with \(e\to\infty\); fix the number of terms and the two designated indices by extraction. Choose an infinite subsequence maximizing the dimension of the vector space of rational linear relations among the \(n\) coordinate sequences (relations must hold at every instance). Every infinite further subsequence has the same relation space. Treat the coordinates as vectors over \(\mathbb Q\), in the vector space of rational sequences. Split their linear matroid into connected components. The spans of distinct components form a direct sum: a dependence crossing components decomposes by successively subtracting multiples of circuit relations until its support is exhausted. Thus the all-ones relation restricts to a zero sum on **each** component. A component with just one odd coordinate among its integer summands is impossible by reduction modulo 2. The two specified indices lie in a common component, hence in a single circuit \(I\) (the standard connected-component theorem for a matroid). [Matroid connectivity and the common-circuit theorem](https://iuuk.mff.cuni.cz/~pangrac/vyuka/matroids/matroid-ch5.pdf)

Choose once and for all a primitive integral relation \(\sum_{k\in I} c_k u_k=0\) on that circuit, with each \(c_k\ne0\). A two-element circuit would force a constant ratio of the two designated coordinates, impossible as \(e\to\infty\). Write \(m=|I|\ge3\), number the terms \(1,\ldots,m\), and on each instance divide the \(c_k u_k\) by their common positive gcd. Denote the results by \(z_k\), and \(H=\max |z_k|\). Then \(z_m=-\sum_{k<m}z_k\) and \((z_1,\ldots,z_{m-1})\) is a primitive integer vector. The designated valuation gap changes by at most a fixed constant, so \(\log H\ge e\log5-O(1)\).

At each place in \(S\cup\{\infty\}\) discard a \(z_k\) of maximal absolute value there. The remaining \(m-1\) entries are independent linear forms on \(m-1\) variables. The discarded finite-place absolute values equal 1 by primitivity; the discarded archimedean absolute value equals \(H\). Thus the product of the absolute values of the retained forms over all the places is exactly
\[
  \frac{\prod_{k\in I} z_k^{[S]}}{H}
   \ \le\ C(c)\,\frac{\prod_{k=1}^{n}u_k^{[S]}}{H}
   \ \le\ C'\, H^{-\epsilon} .
\]
Here the upper bound for the rough part of \(z_k\) uses that dividing integers by their gcd cannot increase it. The final inequality uses \(5^e\le O(H)\) and we may take \(0<\epsilon<1\). There are finitely many ways to discard forms, so fix them by extraction. Schlickewei's \(p\)-adic Subspace Theorem puts these primitive vectors in finitely many proper rational linear subspaces. Infinitely many points in one subspace yield a fixed rational dependence on a proper subset of \(I\) after restricting to a further subsequence and multiplying back by the gcd. This contradicts our choice of subsequence and minimality of \(I\). [Schlickewei's theorem in the required normalization, Evertse, Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf)

**Sharp exponent.** The integer equation \(-1-5^e+(5^e+1)=0\) has three terms and the required parity. The rough part of the product is at most \(5^e+1\). Thus a coefficient greater than 1 in place of 1 in the limiting lower bound is impossible, even at fixed length three. Pure \(S\)-unit inputs have left side 1, so their admissible \(e\)'s are finite. This is consistent with the classical finite-rank unit equation.

**Application to an actual H2 forest with unresolved branches.** Cut at an antichain of actual ordinary vertices \(z_1,\ldots,z_s\), keeping their entire subtrees as single positive integer inputs. Above the cut suppose the five-source product is obtained by at most a fixed number of multiplications/row rules and compressed unary operations (the bounded term count suffices). With ordinary row operations alone, distributing the products and sums gives
\[
              2F(z_1,\ldots,z_s;2,5)-1-5^e=0.
\]
Every term of \(2F\) is even. Coefficients \(\pm1\) and copies of powers of 2 and 5 cause no cost at \(S\); retain summands as indexed terms before collecting. If \(d_i\) is the *total* number of occurrences of \(z_i\) over all expanded monomials (including multiplicity), (1) shows
\[
              \sum_i d_i\log z_i^{[S]}\ge(1-\epsilon)e\log 5.             \tag{2}
\]
For primes outside \(S\), \(z_i^{[S]}=z_i\); for primes in \(S\) the term disappears. This conclusion allows both arbitrary top heights and arbitrary complexity inside the marked subtrees. For a compressed calculation with denominators independent of the marked inputs it remains valid whenever their signed expansion has exactly one odd term and all its factors are \(S\)-units (check before grouping coalescing terms): multiply through by that denominator, whose unique odd term is \(d\), and apply (1) to the endpoints \(-d,-5^e d\). Count \(d_i\) in the resulting expansion. There is no requirement to match the marked subtrees to binary source roots. For fixed overhead, (2) forces at least one *exponentially large* missing tag or growing expression length. It is compatible with the previously proved bounds and does not prove boundedness of \(e\) on arbitrary forests. See [the bounded-expression theorem](PRODUCT_TAGS.md).

