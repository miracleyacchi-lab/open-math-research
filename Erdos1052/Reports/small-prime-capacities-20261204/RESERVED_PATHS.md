# A small path certificate for reserved primes with 3 in a source

Let \(N=2^a5^e\prod_{p\in U}p\) be unitary perfect with all ordinary odd primes singleton. If \(e\equiv2\pmod4\), then \(13\mid5^e+1\) since \(5^2\equiv-1\pmod{13}\). If also \(a\) is odd, \(3\mid2^a+1\). Hence 3 and 13 have already received their unique copies. No ordinary \(p+1\) may contain either prime. In particular \(p\equiv1\pmod3\) for \(p\in U\setminus\{3\}\). Put \(F=\prod_{p\in U}(1+1/p)\). We prove the numerical upper bound
$$F<9921/5000=1.9842.$$

Choose one ordinary child of each nonleaf, by any rule. Every ordinary prime receives at most one copy, so the chosen edges are disjoint ascending paths when read from smaller to larger primes. Their starts are pairwise distinct leaves \(q=2^h5^w-1\), with \(h\ge1,w\ge0\). The only possible leaf not congruent to 1 modulo 3 is 3 itself; it has no ordinary parent and contributes at most 4/3. The same no-parent condition ends a path at 13. Above any other label \(q\equiv1\pmod3\), a parent has form \(p=Mq-1\) with \(M\equiv2\pmod6\), since \(p\) is odd and 1 modulo 3. No such parent may have \(3\mid p+1\) or \(13\mid p+1\), even when its chosen child differs from the forbidden target.

The unconditioned cap for a path beginning at \(q\) is \(L(q)=(q+1)/(q-1)\). The j-th label is at least \(1+2^j(q-1)\), and the infinite abundance product on this minimal sequence telescopes to \(L(q)\). In the verified bound, put \(C(q,d)=(q+1)/q\) at \(q=3,13\), and \(C(q,d)=L(q)\) when \(d=0\) or \(q\ge10000\) at all other labels. In the remaining cases use
$$
 C(q,d)=\frac{q+1}{q}\max\bigl(\{L(38q-1)\}\cup
 \{C(Mq-1,d-1):M=2,8,14,20,26,32,\ Mq-1\text{ eligible}\}\bigr).
$$
Eligibility rejects a parent divisible by any trial divisor up to 300 or the square root of the label, whichever is smaller, and rejects parents whose shifted factors contain 3 or 13. The untested primes and any composite surviving trial division only enlarge this upper estimate. Every omitted multiplier is at least 38, so its complete tail is included, as is the possibility of no continuation.

Multiply \(C(2^h5^w-1,4)\) over prime possibilities in \(1\le h\le17,0\le w\le8\). The omitted leaf paths contribute logarithm at most
$$
 T=3\left(\frac{5}{4\cdot2^{17}}+\frac{1}{4\cdot5^8}\right),
$$
since for all these leaves \(\log L(q)\le2/(q-1)\le3/(q+1)\), and the two parameter tails are geometric. Multiplying the finite rational product by \(1/(1-T)\ge e^T\) gives a rational upper bound strictly below \(9921/5000\). The finite recursion uses only integer arithmetic. It makes no assumptions on the number of branches or on either source's factor sizes. [Independent verifier](verify_reserved_paths.py) · [Exact rational result](RESERVED_PATH_LOG.txt)

For \(a\ge7, e\ge6\), multiplying by \((1+2^{-7})(1+5^{-6})\) still gives strictly less than two. The only positive odd \(a<7\) allowed by H2 is 1. Then \(|U|\le a=1\) by the dyadic budget, whereas the sources require both 3 and 13. Even without those H2 congruence filters, \(a=3\) repeats 3 in the binary source itself, while \(a=5\) puts both 3 and 11 in it and then \(3\mid11+1\). Thus the odd-binary, twice-odd five branch is impossible at every positive odd binary exponent once the five exponent is at least six. In the odd-five branch with \(a\equiv6\pmod{12}\), the two primary sources likewise reserve 3 and 13 with their roles reversed.

The [November forced-core proof, Theorem C](../../Research/undated/global-followup/erdos1052_global_followup_proof.md) already handles the large-index odd-binary, twice-odd branch within H2 and forces several particular parents at \(a\ge14, e\ge41\). The path calculation here gives a separate proof with the smaller cutoffs above. Substituting a reserved prime \(r\) for 13 in both the terminal rule and the forbidden-successor test gives the following rational caps; the same 17 by 9 leaf grid and tail apply.

| Additional reserved prime \(r\) | Strict upper bound on \(F\) |
|---:|---:|
| 7 | 1.8420 |
| 13 | 1.9842 |
| 19 | 1.9243 |
| 31 | 1.9693 |
| 37 | 1.9763 |
| 79 | 1.9860 |
| 157 | 1.9987 |

In particular when 3 is reserved, \(a\ge11\) and \(e\ge6\), none of these seven primes divides either primary source in an exact solution. Even the weakest cap times \((1+2^{-11})(1+5^{-6})\) is strictly below two. The earlier forced-core theorem gives stronger compulsory ordinary edges at its larger cutoffs.

For \(e\equiv4\pmod8\), the source instead reserves 313 and forces the chain \(313\to157\to79\). Here a comparable abundance inequality fails if it uses only closure of the ordinary shifted factors, singleton capacities and those reserved sources. Start from the 29-label set in the [previous forest example](../supply-and-anchors-20261204/COLLISIONS.md), remove 2503, and add 5119 and 8191. The new labels have successors \(2^{10}\cdot5\) and \(2^{13}\), respectively. The resulting 30 primes satisfy all the stated hereditary and reserved-label conditions, and have odd abundance
$$
 \frac{5902958103587056517120000000000000000000000}
 {2951226058307916909590824563889600887731109}>2 .
$$
The remaining unsupplied tips need to be accounted for by the actual primary sources; the example does not assert perfection or compatibility of all those primary factorizations. The verifier checks every incoming ordinary multiplicity and both specified reserved labels directly.
