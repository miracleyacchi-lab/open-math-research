# Effective finite reduction of strict rectangular H3

**Theorem (M).** In the strict range \(4\le a\le b<c<(a-1)(b-1)\), actual critical tangent surjectivity, and hence the official bounded integer witness, hold outside the explicit region
\[
 5\le a<10^8,\qquad a\le b<(100a)^{12},\qquad
           a+b-2<c<(a-1)(b-1).
\]
In particular all admissible triples with \(b\ge10^{120}\) are covered. This is a sufficient outer bound, not a claim that every triple inside this region remains open or that any counterexample exists.

## Proof

Let \(L=a+b-2\) and \(R=\lceil abc/(L+c)\rceil\), and let \(E=ab-R\). The pinned complete four-row theorem, complete short-third theorem and diagonal theorem cover \(a=4\) or \(c\le L\). The only other formats have \(a\ge5\), \(c>L\).

- By [the effective first-axis theorem](EFFECTIVE_FIRST.md), all \(a\ge10^8\) are covered without a width or gap gate. Its proof uses the genuine moving-contact estimates and explicit graph tests at low ratios, explicit old-code expansion at high ratios, and the explicit all-gap near-diagonal sector. Unspecified large-dimension thresholds are not used. The [independent conservative route](FIRST_INDEPENDENT_FALLBACK.md) gives \(10^{26}\) and is not needed for \(10^8\).
- By [the effective outer-width theorem](EFFECTIVE_OUTER.md), any \(a\ge5\) with \(b\ge(100a)^{12}\) and \(c>L\) is covered. The five-row quotient, old-code and nodal bounds used here are finite inequalities; the smallest-gap case uses the pinned four-owner proof.

In the remaining region \((100a)^{12}<10^{120}\). Thus the assertion follows. Each input concerns the actual tangent map: its full minor has total degree at most \(2abc\) and integer coefficients. Interpolation in each coordinate gives the required nonzero value on \(\{0,\ldots,2abc\}\).

Previously proved equality, positive-budget, fixed-width, residue and normal-dimension cases also remove many candidates from the box. The remaining candidates have not been enumerated or fully certified. This is **not** a proof of the unrestricted statement, and a naive enumeration at these bounds is not a practical completion method.
