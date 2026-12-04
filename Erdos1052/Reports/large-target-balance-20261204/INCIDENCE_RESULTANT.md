# A packet-incidence condition for finite H2 forests

Fix \(k\) independent word types with multipliers \(M_i=2^{H_i}5^{W_i}\), \(H_i\ge1\), and odd integer labels \(T_i=M_i b_i-U_i\) at fixed ordinary tips. Let sparse odd binary packet values \(A_j\) satisfy
\[
       A_j=\prod_{i\in E_j}\prod_{\nu=1}^{n_{ji}}
                         (T_i+c_{ji\nu}M_i),\qquad n_{ji}>0.
\]
Each displacement \(c_{ji\nu}\) is a fixed integer. A packet may have many variable prime roots of different word types. Sparse means a quotient of bounded-length sums of elements of one fixed finite-rank rational multiplicative group, with bounded 5-adic valuation for each individual summand, and nonzero denominator, as in [PRODUCT_TAGS.md](PRODUCT_TAGS.md). Each type occurs in a packet. Empty words can be fixed and removed after a subsequence. The five forest can be any fixed branching template using these types, giving the polynomial source equation \(2F(T,M)=1+5^e\), \(F\in\mathbb Z[T,M]\). All actual five vertices must satisfy their ordinary rules. A fixed additional odd cofactor may be included in \(F\).

For a set of types \(I\) put \(h(I)=\{j:E_j\cap I\ne\varnothing\}\). Assume
\[
\tag{*} h(I)\ne h(J) \quad\text{for all disjoint nonempty sets of types }I,J .
\]
**Theorem.** Under (*) all admissible \(e\) are bounded. Actual words occurring on the five side are bounded as well, and \(a\) is bounded when every binary variation is represented by those words. Neither the individual \(T_i\) nor any partial product inside a packet must be sparse. Word orders, multiplicities in packets, displacements at different packet inputs and five-side branching are unrestricted within the fixed data. The bound need not depend only on the incidence pattern, since the sparse descriptions and template also enter.

For example, suppose packets are edges of a connected graph of types, allowing any positive multiplicities at the two endpoints. An infinity/zero assignment as below forces each neighbor of a marked vertex to have the opposite mark, hence by connectedness marks all vertices and defines a bipartition. Conversely a bipartition gives disjoint hitting sets with identical hit lists. Thus any connected graph containing an odd cycle gives finiteness, including a triangle of packets \((1,2),(2,3),(3,1)\), with no singleton packet. A graph with isolated vertices is excluded by hypothesis; for a disjoint union of nontrivial components, (*) holds precisely when each component is nonbipartite.

**Proof.** Introduce independent parameter indeterminates for \(A_j,M_i,Y\). Multihomogenize each packet equation and \(2F-1-Y\) separately with respect to each coordinate pair \([X_i:Z_i]\) replacing \(T_i=X_i/Z_i\). Put \(d_i=\deg_{T_i}F\) in the last equation (use zero for absent types). At the special coefficient point over \(\mathbb F_2\) given by \(A_j=1,\ M_i=0,\ Y=0\), the resulting forms are
\[
 G_j=\prod_{i\in E_j}X_i^{n_{ji}}-\prod_{i\in E_j}Z_i^{n_{ji}},\qquad
                   G_*=-\prod_i Z_i^{d_i}.
\]
There is no common point in \((\mathbb P^1)^k\) over the algebraic closure of \(\mathbb F_2\). If all \(d_i=0\), the last form is a nonzero constant. Otherwise \(G_*=0\) gives an infinity coordinate in \(I=\{i:Z_i=0\}\). Write \(J=\{i:X_i=0\}\), disjoint from \(I\) since the points are projective. A packet's right monomial vanishes exactly if it hits \(I\); its left monomial vanishes exactly if it hits \(J\). Thus \(h(I)=h(J)\), and \(J\) is nonempty because \(I\) hits at least one packet. This contradicts (*).

Here is an elementary elimination certificate that avoids assumptions on a specialized resultant's leading degree. In the affine \(2k\)-variable space, any common zero of the forms must have \(X_i=Z_i=0\) for some \(i\). Each of the \(2^k\) monomials \(u=\prod_i V_i\), \(V_i\in\{X_i,Z_i\}\), therefore vanishes on every common zero. Hilbert's Nullstellensatz places some power of each \(u\) in the ideal of the forms over the algebraic closure. Choose a common \(D\) large enough also for all input multidegrees. Because the forms are multihomogeneous, membership of \(u^D\) uses only coefficient polynomials of the matching component multidegrees (take each required component of one ideal certificate). Every monomial of multidegree \((2D,\ldots,2D)\) is divisible by one of the \(u^D\), by choosing in each pair the variable with exponent at least \(D\). Thus monomial multiples of the forms span that entire component. The finite coefficient matrix with those monomials as coordinates has full rank over the algebraic closure, hence over \(\mathbb F_2\). Choose a maximal square minor of full rank.

Using the same rows and columns in the matrix for the original integral parameter polynomials gives \(\Delta(A,M,Y)\in\mathbb Z[A,M,Y]\). This polynomial takes the value 1 modulo 2 at the special point. At an actual solution all included multiples vanish at \([T_i:1]\), while the monomial \(\prod_i Z_i^{2D}\) takes value 1 there. The evaluation functional is nonzero and annihilates the columns, so \(\Delta(A,M,5^e)=0\).

If \(e\to\infty\), pass to a subsequence with each \(W_i\) fixed or diverging. Clear sparse packet denominators with bounded powers, expand \(\Delta=0\) as a bounded-length unit equation, and use minimal vanishing blocks as in [the packet norm proof](PRODUCT_TAGS.md). Terms involving \(Y=5^e\) or high-\(W_i\) multipliers have divergent 5-adic valuation and the remaining terms have bounded valuation. Consequently \(\Delta(A,M',0)=0\) after setting the high multipliers to zero and retaining the others; the \(A_j\) still have their true values and sparse clearing denominators are nonzero. But every \(M_i'\) is even, every \(A_j\) is odd, and hence \(\Delta(A,M',0)\equiv1\bmod2\). This proves the theorem.

The condition has a precise limitation in this method. If disjoint \(I,J\) with the same hit set exist, and \(I\) contains a type occurring in \(F\), then at the special point assign \([1:0]\) on \(I\), \([0:1]\) on \(J\), \([1:1]\) elsewhere. This is a common projective root, so the full-rank-at-this-point certificate just proved cannot be obtained. It is not an actual integer counterexample. Special interlaced packet identities can still eliminate some such cases; see [interpolation](INTERPOLATED_PACKETS.md).

[Exact incidence and finite-field certificate controls](verify_incidence_resultant.py). The finiteness proof uses the classical Nullstellensatz and the [Evertse–Schlickewei–Schmidt unit equation theorem](https://annals.math.princeton.edu/2002/155-3/p04).


The implication from the packet product equations to identical hit sets, and exclusion of points at infinity, were verified over arbitrary types satisfying the integral-domain product-zero law in [PacketIncidence.lean](PacketIncidence.lean). [Kernel replay](PACKET_INCIDENCE_KERNEL.txt). The finite replay includes 814 graphs with no isolated vertex and, for the triangle, full rank 27/27 in degree (2,2,2), while the three-vertex path has rank 24/27. [Log](INCIDENCE_LOG.txt). For the ideal membership used in constructing the certificate, see [the Hilbert Nullstellensatz](https://stacks.math.columbia.edu/tag/00FS).
