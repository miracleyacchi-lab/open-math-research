# Small-prime capacity versus the density of eligible branches

Fix a finite set \(P\) of odd primes, and let \(N\) be unitary perfect. Put \(C_P(N)=\sum_{r\in P}v_r(N)\). For \(x\ge3\) let \(S\) be *any* subset of odd prime bases \(p\le x\) of \(N\) whose exponents \(t_p\) are odd. These can include both singleton leaves and repeated odd powers. Set \(g(p)=\sum_{r\in P}v_r(p+1)\). For each integer \(h\ge0\),
\[
 C_P(N)\ \ge\ h|S|-\sum_{2<p\le x}(h-g(p))_+.                    \tag{1}
\]
Indeed \(p+1\mid p^{t_p}+1\), so the contributions from these sources already sum to at least \(\sum_{p\in S}g(p)\); all the other source contributions are nonnegative. Each \(g(p)\ge h-(h-g(p))_+\). The sum on the right is over **all** odd primes up to \(x\), making the bound independent of which label subset survives.

For each fixed \(h\) the summand is a bounded function modulo \(\prod_{r\in P} r^h\). The fixed-modulus prime number theorem shows its mean over primes is \(D_h=\mathbb E(h-G)_+\), where \(G=\sum_{r\in P}G_r\) with independent coordinates and
\[
 \Pr(G_r=0)=\frac{r-2}{r-1},\qquad \Pr(G_r=j)=r^{-j}\quad(j\ge1).
\]
Indeed \(\Pr(G_r\ge j)=1/\varphi(r^j)\), by equidistribution and CRT. Thus for \(|S|/\pi(x)\to\delta\), \(\liminf C_P(N)/\pi(x)\ge\sup_{h\ge0}(h\delta-D_h)\). This is the optimal bound for the **selection cost** \(\sum g(p)\) using just the set size: selecting the least expensive \(g(p)\)'s attains it asymptotically. For \(0<\delta<1\), take the least \(h\) with \(\Pr(G\le h)\ge\delta\), select all primes with weight below \(h\), and as many with weight \(h\) as required, up to \(o(\pi(x))\) at an endpoint. For \(\delta=0\) the empty selection works, and \(\delta=1\) choosing all labels gives the mean by the progressions estimate in [the mesh analysis](MESH_CAPACITIES.md). This sharpness statement concerns label selection, without the other equations of unitary perfection. [Fixed-modulus PNT, Theorem 11.2](https://metaphor.ethz.ch/x/2018/hs/401-3100-68L/IANTnotes2018.pdf#page=83)

For \(P=\{3,5,7,11\}\), the uncharged fraction is exactly \(9/32\). Also \(\Pr(G=1)=2089/6160\), whence \(D_1=9/32\) and \(D_2=2777/3080\). For example, arbitrary sparse or dense supports satisfy, unconditionally as \(x\to\infty\),
\[
 C_P(N)\ge \max(0, |S|-(9/32)\pi(x),\ 2|S|-(2777/3080)\pi(x))+o(\pi(x)).
\]
The error is independent of \(N\), since it comes only from counting residue classes among all primes.

## Allowing a separate even exponent at every prime

Suppose instead \(S\) consists of arbitrary odd prime bases with \(4\nmid t_p\). For \(j=0,1\) put \(g_j(p)=\sum_{r\in P}v_r(p^{2^j}+1)\) and \(H(p)=\min(g_0(p),g_1(p))\). Since \(p^{2^j}+1\mid p^{t_p}+1\) when \(j=v_2(t_p)\), inequality (1) holds with \(H\) in place of \(g\). This optimizes separately over both exponent parities for each included base, using its actual residues. For the four primes above, \(H(p)>0\) requires both of the following, except at the four prime moduli themselves:
* \(p\equiv2,3\pmod5\), as only 5 among the four can divide \(p^2+1\);
* \(p\equiv-1\pmod r\) for some \(r\in\{3,7,11\}\), as 5 cannot divide \(p+1\) in the first case.

These two conditions are also sufficient. Their joint prime density is \((1/2)(1-(1/2)(5/6)(9/10))=5/16\). In particular among *all* odd prime bases of \(N\) up to \(x\), writing their number as \(n_x\) and writing \(k_x\) for the number with \(4\mid t_p\),
\[
 k_x+C_P(N)\ \ge\ n_x-(11/16)\pi(x)+o(\pi(x)).                   \tag{2}
\]
This is an explicit trade-off between raising the small targets and choosing exponents with larger 2-adic order. Unlike a support density assumption, (2) holds at every cutoff with an error depending only on the cutoff.

In the special local model where every odd prime label \(p\le x\) is required and its exponent may be chosen independently with \(4\nmid t_p\), the *minimum total incoming valuation from these odd labels* is
\[
 \sum_{2<p\le x}H(p)=(26371/77112+o(1))\pi(x).                  \tag{3}
\]
The finite minimum uses \(t_p=1\) or 2 independently at each vertex. For a uniformly random reduced residue at the required prime powers, put \(T=G_3+G_7+G_{11}\) with independent laws as above. The square roots of \(-1\bmod5^j\) are exactly two for each \(j\ge1\), since both roots modulo 5 are simple and each lifts uniquely. In these classes 5 does not divide \(p+1\). Thus \(\Pr(H\ge j)=\frac12 5^{-(j-1)}\Pr(T\ge j)\). Summing gives
\[
 \mathbb E H=\frac58\biggl(1-\prod_{r=3,7,11}\Bigl(\frac{r-2}{r-1}+\frac1{5r-1}\Bigr)\biggr)=\frac{26371}{77112}.
\]
The product indexed here ranges only over the three displayed primes. To justify passage from truncated averages to the prime average, \(H\le g_0\), and the tails of \(g_0\) are uniformly integrable by the prime first-moment limit for \(g_0\) just proved and its fixed-level CRT law. Formula (3) counts supply before target subtraction. Bounds on the exponents at the four target primes are necessary to convert it into excess. Choosing every exponent divisible by 4 removes this particular obstruction entirely. Nor does (2) force a sparse set of extremely large suppliers to meet the positive-density classes. These restrictions explain why an estimate of the count of anchors alone still does not follow.

[Finite CRT and known-number replay](verify_local_cost_distribution.py)

[Lean 4.33.1 code](LocalCostEnvelope.lean) proves the threshold inequality for any finite list of labels with any Boolean selection. Kernel reduction also counts 480 units modulo 1155, 135 of zero singleton cost and 150 with a forced cost for both exponents 1 and 2. [Compilation and kernel replay](LOCAL_COST_LEAN_LOG.txt)
