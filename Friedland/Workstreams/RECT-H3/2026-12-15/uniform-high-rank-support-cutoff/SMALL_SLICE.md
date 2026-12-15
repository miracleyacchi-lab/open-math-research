# Simultaneous exclusion by individual matrix rank

This complements [the Gale-rank exclusions](../uniform-gale-rank-four-exclusion/LEDGER.md). Here \(p=\dim\langle F_i\rangle\) is the rank of a general array and \(k\) is the common matrix rank of its individual forms. Assume a hypothetical generic defect in strict rectangular H3, so \(p\ge5\). We prove that \(k=2\) is impossible, and that \(k=3\) is impossible if the complementary restriction of the span to each labelled pair's two kernels is zero. The assertions concern **all** \(p\ge5\) within the indicated branches.

## Matrix rank two

The own-pair incidence gives \(r\le2(a+b-4)\). If \(a=4\), evaluating the real critical count at \(c=b+1\) gives \(r\ge2b\), so \(r=2b\). The [all-axis divisibility theorem](../all-axis-budget-and-uneven-benchmark/PROOF.md) rules out a defect. If \(a\ge5\), monotonicity in \(c\) gives
\[
r\ge \frac{ab(b+1)}{a+2b-1}\ge \frac{ab}{2}-\frac{a(a-3)}4 .
\]
Thus \((a-4)b\le(a^2+5a-32)/2\). As \(b\ge a\), the bound implies \(5\le a\le9\), and substitution bounds \(b\le9\). The exact ceiling sieve in [check.py](check.py), after using published all-axis and [width-three denominator](../three-slice-exact-dependent-packets/PROOF.md) theorems, leaves exactly four formats. All four have true full-rank tangent witnesses from the script. This excludes \(k=2\) for every \(p\), independently of the complementary restriction.

## Matrix rank three, zero complementary block

Use the companion [joint-support lemma](SUPPORT.md). For \(k=3\), zero complementary restriction gives pair-steps \(u,v\ge1\), \(u+v\le3\). A step equal to \(k-1=2\) is excluded by the companion lemma for every \(p\). The other case \(u=v=1\) has joint support dimensions \(T=U=4\). There the support inequality gives
\[
3(r-16+p)\le4(a+b-8).
\]
Use \(2r\ge3(a+b)+c-14\) from [the rank-three argument](../uniform-gale-low-rank-reduction/RANK_THREE.md). This yields \(a+b+3c\le74-6p\le44\), hence \(b\le9\) since \(a\ge4,\ c\ge b+1\). The exact sieve uses \(p\ge5\) in the preceding inequality and the additional necessary \(r\le3(L-3)\). It leaves eight formats after the previous theorems. The verified union of the two finite lists has nine formats. In each case, the literal tangent Jacobian has rank \(abc\) over both \(\mathbb F_{1009}\) and \(\mathbb F_{1013}\) by [check.log](check.log); one prime suffices to certify a nonzero integer minor. The bounded-coordinate conclusion follows as before by interpolation of the nonzero Jacobian minor.

These are finite residuals **after** proved dimensional restrictions. They do not settle the case \(k=3\) with nonzero complementary restriction, or \(k\ge4\) generally. No Lean or official submission.
