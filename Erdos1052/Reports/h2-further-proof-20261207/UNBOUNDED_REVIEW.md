# Review of the unbounded-X continuation

2026-12-07 JST. Reviewer: root, independently of the author of UNBOUNDED_X.md.

The complete final note (Git blob 89bfb1242cb314893ede9d566cb43239df7725e0; SHA256 5ff9b8f838dcc72741c63b33586f395794a467e112b1e35a4684d8bece19f701) was read. The three elementary propositions are valid with their stated scopes.

## Checks of the arguments

1. If an odd ordinary prime \(p\mid\beta^n+1\), its order is \(2d\) with \(d\mid n\), \(n/d\) odd, and \(p\nmid d\). Odd-prime lifting gives \(v_p(\beta^n+1)=v_p(\beta^d+1)+v_p(n)\). Since \(2d\mid p-1\) and \(p\nmid(p-1)/(2d)\), the first term equals \(v_p(\beta^{p-1}-1)\). The claimed valuation identity and both directions of the valuation-one criterion follow. The criterion concerns source squarefreeness; it supplies none of the descendant or cross-source conditions.

2. For prime \(q>18013\), every listed divisor \(d\) in the target's five-exponent filters satisfies \(5\le d\le38<q\). If \(4q\equiv d\pmod{2d}\), then \(d\mid4q\), forcing \(d\mid4\), impossible. The three excluded odd divisors cannot divide \(q\), and \(4q\) has 2-adic valuation exactly two. The assertion covers exponent filters only. The cyclotomic quotient has residues \(q\) modulo 626 and 1 modulo \(q\), so it is coprime to both. Every prime factor has order either 8 or \(8q\); order 8 is excluded by coprimality with 626. No primality or squarefreeness of the quotient itself is assumed.

3. For fixed finite ordinary-prime set \(S\), the period in Proposition 3 includes every required filter modulus and every \(p(p-1)\). Euler's theorem modulo \(p^2\) applies because \(p\ne5\). Thus \(e=4+kT\) reproduces the divisibility and square-divisibility data of 626 at every fixed probe. The explicit target moduli make \(T>37\), so \(k\ge1\) also satisfies \(e\ge41\). The complete detected component \(313\to157\to79\) is correct, and the displayed trial-division remainders certify all three prime labels. No other fixed probe is a source divisor. New prime factors outside the fixed set remain uncontrolled.

## Limits retained

The residue data of \(e=4+kT\) are not actual H2 solutions and do not prove that the whole five-source forest is admissible. A new root outside \(S\) can have a square factor or collide with a detected component. The proof therefore limits a specified kind of fixed finite root screen, not arbitrary finite proofs, growing-prime arguments, or the prospect of H2 itself.

The \(e=4q\) discussion and the progression \(e=4+kT\) are separate statements. The latter does not claim a prime odd part and invokes no theorem about primes in progressions. The former uses only unboundedness of the primes and elementary modular arithmetic.

The inherited divisor-packing estimate is used to identify an unclosed case, not as newly proved input. No bound on \(X\), \(a\), \(e\), leaves, or internal exceptions follows from these propositions. No new Lean or other proof-assistant check is claimed.
