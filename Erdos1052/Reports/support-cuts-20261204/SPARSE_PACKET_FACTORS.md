# Automatic calibration from growing binary factors

In the [independent word theorem](SPARSE_TAG_WORDS.md) the word of type \(i\) is tested on a fixed ordinary tip \(b_i\ge3\), with output \(T_i=M_i b_i-U_i\). Its five-side occurrences can be nested. The following extension allows sparse quotients and identifies when each genuine binary prime root supplies such a calibration automatically.

## Ratios of sparse sums

One common finitely generated group \(\Gamma\subset\mathbb Q^*\) containing \(2,5,-1\) suffices. Allow \(T_i=N_i/D_i\), where \(D_i\ne0\) and both \(N_i,D_i\) are sums of at most \(L\) elements of \(\Gamma\). Assume that the 5-adic valuation of every *individual summand* in these representations has absolute value at most a fixed \(V\). Fixed rational coefficients can be included in \(\Gamma\) and \(V\). There is no restriction on the valuation after summing a denominator. Then the finiteness conclusion in [SPARSE_TAG_WORDS.md](SPARSE_TAG_WORDS.md) still holds.

Indeed the five-source expression in the rewritten maps \(z\mapsto T_i+M_i(z-b_i)\) is a fixed polynomial in the symbols \(T_i,M_i\). Choose fixed exponents \(s_i\) at least its degree in \(T_i\). Multiply the full equation, including the terms \(-1-5^e\), by \(D=\prod_i D_i^{s_i}\ne0\). Expand every resulting numerator and denominator factor as its indexed sum. Each term now lies in the same finite-rank group after adjoining fixed coefficients; the number of terms is bounded. As in the independent word theorem, take a subsequence on which each \(W_i\) is constant or tends to infinity, and suppose \(e\to\infty\). Terms carrying \(5^e\) or a multiplier \(M_i\) from a divergent \(W_i\) have valuations tending to infinity. Every other individual term has bounded valuation, since the number of factors from the sparse representations is bounded. Evertse–Schlickewei–Schmidt, applied to minimal zero blocks, forces the bounded-valuation terms to sum to zero. Their sum is exactly \(D(C\prod z_{\mathrm{cut}}-1)\), with the positive truncated labels of the independent word theorem and \(C\ge2\). This integer or rational is nonzero. The same argument covers \(D\) with unbounded valuation. [Finite-rank theorem, Theorem 1.1](https://annals.math.princeton.edu/2002/155-3/p04)

## The binary factors need no preassigned labels

Suppose in a family of genuine solutions the binary source has the form
\[
 2^a+1=C_B\prod_{i=1}^k T_i
\]
with \(C_B\) fixed (a uniformly bounded positive integer also suffices), and the \(T_i\) distinct ordinary **prime** roots testing all word types. All five-side variation is through these types on a fixed scaffold as above. In a diverging sequence of exponents \(a\), suppose that \(2^a+1\) can be partitioned into \(k\) positive integer factors, each tending to infinity and each admitting a uniformly sparse rational representation as above. Each factor must contain one of the variable prime roots, since otherwise it divides \(C_B\). The roots occur at most once in the factorization outside \(C_B\) and each prime occurrence can be assigned to just one factor. More explicitly, distribute the \(k\) prime occurrences and the fixed occurrences from \(C_B\) among the factors; size forces each factor to get a prime from the former collection. Pigeonhole gives exactly one per factor, and only finitely many assignments of the fixed occurrences and permutations. Each \(T_i\) is therefore a packet divided by a bounded cofactor. These are valid sparse rational calibrations. If there are more than \(k\) growing integer factors, the size and occurrence count already contradict the binary equation. Neither argument requires separately assuming their pairwise coprimality.

Bounded \(e\) bounds all words that occur on the five side. For the application to \(a\) take each of the \(k\) growing types to occur there. Equivalently one may allow additional binary types known to be bounded. Then the binary equation bounds \(a\). An unrestricted binary-only word is outside this conclusion.

## Divisor chains and the odd part of the exponent

For a chain \(b_1\mid b_2\mid\cdots\mid b_k=a\) with odd quotients \(b_{j+1}/b_j\ge3\), split the binary source into \(2^{b_1}+1\) and the \(k-1\) quotients
\[
            (2^{b_{j+1}}+1)/(2^{b_j}+1).
\]
These are positive integers. They all grow when \(b_1\to\infty\), and each has a two-term numerator and a denominator of at most two terms, all powers of 2. This includes variable quotients. Let \(a=2^v m\) with \(m\) odd and let \(\Omega(m)\) count prime factors with multiplicity. If \(\Omega(m)\ge k\), delete the smallest \(k-1\) odd prime factors from \(a\) to form \(b_1\), then restore them one at a time. If \(m\) has \(n\ge k\) prime factors, the mean log of the smallest \(k-1\) is at most the full mean, so \(b_1\ge 2^v m^{1-(k-1)/n}\ge a^{1/k}\). Thus every divergent sequence in the matched prime model eventually has \(\Omega(m)\le k-1\).

There is a sharper count when \(\Omega(m)\le k-1\). For \(z=2^{2^v}\), use the exact factorization
\[
 2^a+1=\prod_{d\mid m}\Phi_{2d}(z),\qquad
 \Phi_{2d}(z)=\prod_{j\mid d}(z^j+1)^{\mu(d/j)}.
\]
Each cyclotomic factor is a quotient of products of at most \(2^{\omega(d)}\le2^{k-1}\) binomials. Expanding these binomials gives boundedly many powers of 2 with indexed terms retained, even for changing \(d\). If at least \(k\) such factors tend to infinity, take \(k-1\) of them and use the full binary source divided by their product as the final packet. This provides the required \(k\) growing, uniformly sparse rational packets. Hence fewer than \(k\) canonical factors can diverge together.

Explicitly pass to a subsequence where \(m=c\prod_{j=1}^s p_j^{t_j}\), with \(c\) and all positive \(t_j\) fixed and the distinct primes \(p_j\to\infty\); \(s=0\) is allowed. The bounded \(\Omega(m)\) permits this extraction. For fixed \(v\), precisely the divisors \(d\nmid c\) give a growing factor: \(\Phi_{2d}(z)\asymp z^{\varphi(2d)}\) uniformly for real \(z\ge2\), and \(\varphi(2d)\to\infty\) when \(d\to\infty\). The estimate follows from the Möbius product for \(\Phi_n(z)/z^{\varphi(n)}\) and convergence of \(\sum_{j\ge1}|\log(1-2^{-j})|\). For \(v\to\infty\) every factor diverges. The respective necessary inequalities are
\[
 \tau(c)\left(\prod_{j=1}^s(t_j+1)-1\right)\le k-1,
 \qquad \tau(m)\le k-1.
\]

## Two growing roots

For \(k=2\), \(a=2s\) with \(s\) odd gives two growing integer packets \(2^s+1\pm2^{(s+1)/2}\); their product is \(2^{2s}+1\). Thus any genuine paired two-word template of the stated form has only finitely many realizations on \(a\equiv2\pmod4\), independently of the two words' charge ratios. In particular this covers its odd-\(e\) H2 branch, where \(3\mid5^e+1\) and exact H2 forces \(a\equiv2\pmod4\) by the prior [parity analysis](../joint-leaf-allocation-20261203.md). More generally, any hypothetical divergent sequence for two pairs has, after extraction, either \(a=2^v\) with \(v\to\infty\), or \(a=2^v p\) with fixed \(v\ne1\) and odd prime \(p\to\infty\). The numerical and structural results for arbitrary independent word charges appear in [UNTAGGED_PAIRS.md](UNTAGGED_PAIRS.md). The template leaves general H2 forests unrestricted outside this argument.

**Both exponents in the simple paired model.** When each word occurs once above a fixed tip on each side, the source roles can be interchanged. Calibrate the five-side roots using sparse rational sums of powers of 5 and use 2-adic valuation on the binary equation. Now high terms include \(2^a\) and slots with \(H_i\to\infty\); the truncated binary root at each such slot equals its calibrated five-side root, and every other binary root retains its true value. Every truncated root is therefore at least 3 even if the fixed binary cofactor is 1. The same chain and packet conclusions apply to the odd part of \(e\), with 5 in place of 2 in the binomials. For \(k=2\) in H2, \(8\nmid e\) bounds its dyadic part and the odd-\(e\) branch was excluded above. Consequently divergent pairs in this model must, after extraction, have \(e=2r\) or \(e=4r\) with an odd prime \(r\to\infty\), in addition to the stated restrictions on \(a\). This symmetric conclusion uses the simple two-source paired layout.

**Arithmetic controls.** For all five known unitary perfect numbers in increasing order the canonical packets were respectively \((3),(5),(3),(5,13),(5,13,4033)\), with \(4033=37\cdot109\). Exact multiplication verified every source and every full unitary-perfect identity. For \(1\le a\le300\), direct integer arithmetic verified all 500 smallest-factor chains with \(1\le k\le\Omega(m)\), including \(b_1^k\ge a\). For the same exponents the binomial Möbius quotient equalled independent cyclotomic-polynomial evaluation for all 987 divisors \(d\mid m\). These finite checks exercise the packet identities; the growth and unit-equation conclusions use the proofs above.
