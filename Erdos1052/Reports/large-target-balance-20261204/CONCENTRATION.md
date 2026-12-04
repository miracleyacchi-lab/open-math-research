# No bounded list of vertices can absorb the entire source budget

In the five forest of H2 write \(m_v=2^{h_v}5^{w_v}\). In **any** sequence of genuine solutions with \(e\to\infty\), for every fixed positive integer \(k\),
\[
 \limsup\frac{\text{sum of the }k\text{ largest values of }\log m_v}{e\log5}\le1-2^{-k}.
\]
There is no restriction on the number of ordinary vertices, the number or degree of forks, the word lengths or the depth of the chosen vertices. In particular a single vertex anywhere can carry at most \((1/2+o(1))e\log5\) in *combined* dyadic and five-adic charge. Equivalently there is an error-dependent qualitative threshold uniform in the forest. The binary forest has the same bound with \(a\log2\) whenever \(5\mid2^a+1\), including all candidates in both exceptional congruence classes. No matching between the sources is needed.

**General theorem.** Fix an odd prime \(r\) and a finite set of primes \(S\) containing \(2,r\). In any exact unitary perfect number take a primary repeated row \(r^t+1\). Expand its odd singleton recipients, stopping on receiving 2 or a repeated odd prime. Every singleton has a unique incoming copy, and edges between singletons strictly decrease. Let \(c\) be the product of all directly stopped factors, including multiplicities; it is even. At a singleton \(v\) let \(m_v\) be the product of its stopped factors, including all copies of 2. Then
\[
 v=m_v\prod_{\rm children}v_j-1,\qquad r^t+1=c\prod_{\rm roots}v.
\]
Treat \(c\) as one further multiplier position. Write \(m_v=s_v d_v\), with \(s_v\) supported on \(S\) and \(d_v\) supported outside \(S\). For any at most \(k\) marked positions, as \(t\to\infty\),
\[
             L:=\sum_{\rm all}\log d_v+\sum_{\rm unmarked}\log s_v
             \ \ge\ (2^{-k}-o_{k,S}(1))\,t\log r.                         \tag{1}
\]
All other primes and exponents may vary. Hence the sum of the self-return valuations at any \(k\) positions, divided by \(t\), has limsup at most \(1-2^{-k}\).

**Proof.** Substitute an independent variable \(X_i\) for the \(S\)-part at each mark. The integral polynomial \(P\) for the whole source product is multilinear, since every variable occurs once in the arithmetic expression. In particular it has at most \(2^k\) different monomials. Its coefficient norm satisfies
\[
                        \log\|P\|_1\le L+O(k).                              \tag{2}
\]
To verify this uniformly in the size of the forest, collapse each complete unmarked subtree containing no marks to its actual label, at most the product of its multipliers. At each remaining node form a norm majorant by multiplying its child majorants and its full multiplier (unmarked), or its \(d_v\) (marked), and adding one. The direct step has no addition. Marked nodes incur a correction factor at most 2 beyond multiplication. In the active forest choose one active child at each nonleaf; the selected edges form at most \(k\) chains, since their distinct lower endpoints are marked leaves. Break the chains at their marks. There are at most \(2k\) nonempty stretches of unmarked vertices. On a stretch the pre-addition products, read upwards, are at least \(2,4,8,\ldots\), since every unmarked multiplier is at least 2 and side factors are at least one. The log corrections on a stretch sum to at most \(\sum_{j\ge1}2^{-j}=1\). Thus (2) holds with error at most \(k\log2+2k\). A marked direct factor is handled last without an addition.

At \(X_i=s_i\) every monomial of \(P\) evaluates to an even integer: the direct factor \(c\) remains present, including its variable if marked. The [two exceptional summands inequality](LARGE_COEFFICIENT.md) applies to \(P-1-r^t=0\) with separation at 2 and valuation gap at \(r\). Only the coefficients contribute to the product outside \(S\); this product is at most \(\|P\|_1^{2^k}\). This proves (1). Telescoping yields \(\prod_{\rm all}m_v=(r^t+1)\prod_{\rm singleton\ vertices}(1+1/v)\), with the last product at most 2 by perfection. Subtracting (1) gives the self-return conclusion. In H2 all stopped factors lie in \(S=\{2,5\}\). On the binary source when its direct factor is divisible by 5, use 5 for the monomial divisibility test and the gap at 2.

**A sharper single-vertex estimate.** Let \(p\) be any ordinary vertex of the H2 five forest and \(D\) the product of its ordinary children. Freeze everything else. Before its direct factor \(c=2\) the source product is an affine function \(\alpha p-\beta\) with integral \(\alpha\ge1\), \(0\le\beta<\alpha\). Compose \(z\mapsto Kz-1\), \(K\ge2\), along the path to the source, then multiply by the other roots. On substituting \(p=m_pD-1\) one gets
\[
                 c\alpha Dm_p-c(\alpha+\beta)-1-5^e=0 .
\]
The \(S\)-free product of the even terms is at most \(2\alpha^2 D\), and \(\alpha\asymp 5^e/p\), \(m_pD=p+1\). Thus uniformly over the choice of the vertex,
\[
                  \log p+\log m_p\le(1+o(1))e\log5 .
\]
On the binary source with \(c=5^{b_0}\ge5\), the same argument gives \(\alpha\asymp 2^a/(cp)\), and hence the analogous bound with \(a\log2\). Neither estimate presupposes a size bound on the complementary cofactor.

For a fixed repeated odd base \(r\) with at most \(k\) distinct self-return positions, (1) has a useful interpretation. At least \((2^{-k}-o(1))t\) copies of \(r\) must then be supplied by the **other source forests**, namely the binary and other repeated rows together with their singleton descendants. Arbitrarily many self-return positions remain possible. Without restricting their number there is a weaker unconditional [logarithmic cross-supply bound valid even for moving bases](MASS_CUTS.md). The losses here concern return to the *same source* after arbitrary singleton paths; they are different from one-step leakage below the Stewart threshold. [Exact finite controls](verify_rough_frontiers.py).



**Binary roots, without a fixed separating prime.** The same estimate (1), with fixed S containing 2, holds on a binary forest if its direct stopped multiplier is greater than 1, or if one ordinary binary root subtree is disjoint from all marks. That multiplier, or the unchanged odd root, divides every evaluated monomial and divides neither 1 nor a power of 2. Apply the moving-common-divisor form of the two exceptional summands inequality. An unchanged subtree is already counted in the norm estimate. In particular, if the number of ordinary binary roots tends to infinity, no fixed number of multiplier positions can concentrate the dyadic source budget, regardless of the parity class of the exponent. In H2, violation of the bound by a fixed margin on a diverging sequence forces at most k ordinary binary roots, with every root subtree meeting a mark and no direct five factor.
