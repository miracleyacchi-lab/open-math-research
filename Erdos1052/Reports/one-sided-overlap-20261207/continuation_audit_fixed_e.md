# Fixed-five-exponent continuity and primary-source audit

Date: 2026-12-07 JST. Reviewer: `/root/continuation_audit`.

Status: independent applicability audit and elementary exact consequences of already recorded cut identities. No general finiteness theorem, H2 proof, formal analytic verification, or literature-priority claim is made.

The exact target is `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`, declaration blob `b9ea54b770ec502f2dc5884bfa3e4178546b9985`. The literal target includes even five-exponents and requires `e >= 41`. Its odd-e residue premise is conditional on odd e. This audit does not replace those premises by the smaller odd-e-only branch.

## 1. Exact setting

Let `a,e >= 1` and let P be a finite set of distinct primes different from 2 and 5, satisfying

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p. \tag{E}
\]

Ordinary unique supply gives the two intrinsic complete forests D2 and D5. For a vertex set S define

\[
F(S)=\prod_{p\in S}(1+1/p),\quad
H(S)=\sum_{p\in S}v_2(p+1),\quad
W(S)=\sum_{p\in S}v_5(p+1).
\]

Put `c=v5(2^a+1)`, `X=c+W(D2)`, and `Y=H(D5)`. The component identities are

\[
(2^a+1)F(D2)=2^{a-Y}5^X,
\qquad
(5^e+1)F(D5)=2^{Y+1}5^{e-X}. \tag{1}
\]

The already established full-balance 41 exclusion gives `c <= 1`; it does not bound X. At fixed e, D5 is completely determined by recursive factorization of `5^e+1`, so D5, X, Y, and `T=5^X/2^Y` are fixed. Any common ordinary prime retains its source colour. These are inherited facts, not discoveries of this audit.

## 2. Fixed-e pairs have an exactly shared integer defect

Take any two actual E endpoints with the same e. Relabel them so `a' >= a`. Set

\[
I=D2\cap D2',\quad U=D2\setminus I,
\quad V=D2'\setminus I.
\]

The intersection I is downward closed in each forest. Let R be the product of its intrinsic ordinary roots, with R=1 if I is empty. Define

\[
k=Y+H(I),\qquad K=X-W(I),
\qquad \delta=5^K R-2^k. \tag{2}
\]

Here `k <= a <= a'`, `K=c+W(U)=c'+W(V) >= 0`, and k is positive. The common-core-defect manuscript already supplies the positivity `delta >= 1`. It can also be seen directly: telescoping gives

\[
F(U)=\frac{2^{a-k}5^K R}{2^a+1}\ge1,
\]

so `5^K R >= 2^k+2^{k-a}>2^k`. The left side and `2^k` are integers. Since R is odd, delta is odd.

Define the shifted-source integers

\[
J=1+(2^a+1)(F(U)-1),\quad
J'=1+(2^{a'}+1)(F(V)-1).
\]

Exact cancellation, with no asymptotic hypothesis, gives

\[
\boxed{J=2^{a-k}\delta,\qquad
J'=2^{a'-k}\delta.} \tag{3}
\]

In particular

\[
J'=2^{a'-a}J,
\qquad
2^{a'}+J'=2^{a'-a}(2^a+J). \tag{4}
\]

Equation (3) is a specialization of the existing integer-defect formula, and (4) agrees with the normalized-shift equality already recorded in the source-scale-phase report. They are written explicitly here to explain the remaining analytic obstruction.

### 2.1 Why a same-base moving-gcd application fails

The two positive shifted integers have the exact gcd

\[
\boxed{\gcd(2^a+J,2^{a'}+J')=2^a+J.} \tag{5}
\]

If one tries to encode them by the single S-unit argument `x=2^a`, the polynomials are

\[
f(x)=x+J,\qquad
g(x)=2^{a'-a}x+J'=2^{a'-a}f(x).
\]

They are proportional, so the coprimality premise of Grieve–Wang Theorem 1.2 fails exactly. If instead one uses two coordinates `2^a,2^{a'}`, multiplicative dependence is present. Thus the distinct-prime-base argument used for cross-source colour switches cannot simply be reused on this fixed-e residual.

This is an exact obstruction in actual pairs, not a constructed infinite counterexample to finiteness. The known pair `(a,e)=(2,1)` and `(6,1)` has `I=empty`, `X=1`, `Y=k=2`, `K=1`, `R=1`, `delta=1`, `J=1`, and `J'=16`; indeed the shifted numbers are 5 and 80. Both endpoints are outside H2.

### 2.2 Exact strength of the source-scale edit premise

For the older endpoint let

\[
L_a=\log(1+2^a(F(U)-1)).
\]

The exact formula

\[
1+2^a(F(U)-1)=\frac{2^aJ+1}{2^a+1}
\]

implies

\[
\log J-\log(1+2^{-a})\le L_a\le\log J. \tag{6}
\]

The analogous inequality holds at a'. Since `J' >= J`, the largest of the two binary edit costs differs from

\[
(a'-k)\log2+\log\delta \tag{7}
\]

by at most `log(1+2^-a')`. Five-side edits are empty at fixed e. Therefore, along any fixed-e sequence of pairs with `a' -> infinity`, the source-scale small-edit hypothesis is equivalent to the two simultaneous conditions

\[
a'-k=o(a'),\qquad \log\delta=o(a'). \tag{8}
\]

All terms are nonnegative, so no cancellation is hidden in this equivalence. The first condition says that the common binary core carries all but o(a') of the dyadic charge; it also forces `a'-a=o(a')`. The second controls the integer defect. Merely fixing e or fixing the total five-charge establishes neither condition.

Another exact expression is

\[
\delta=2^k\left(\frac{T}{F(I)}-1\right). \tag{9}
\]

If (8) holds, then `k=a'+o(a')` and

\[
\frac{T}{F(I)}-1=2^{-k+o(k)}.
\]

Thus one needs source-scale accuracy of the common-core abundance, not just convergence `F(I)->T`. This implication is a quantitative restatement of the inherited defect and source-scale conditions. It does not prove the required accuracy for arbitrary incomparable supports.

## 3. What the classical finiteness theorems actually fix

The primary 1966 paper by M. V. Subbarao and L. J. Warren was opened and its Theorems 3 and 4 read on printed pages 152–153. Theorem 3 fixes the exponent of 2. Theorem 4 fixes the number of distinct prime factors. Their use of a bounded component count is essential: after extracting a finite constant part, the abundance of the finitely many remaining prime-power components tends to 1. Neither theorem fixes only the exponent of 5 while allowing the exponent of 2 and the number of ordinary primes to grow. [SW]

For completeness, bounded ordinary-prime count would indeed close the present fixed-e branch. If a sequence of distinct fixed-e E solutions had bounded |P|, then after subsequence extraction every ordered ordinary-prime position would be constant or tend to infinity. Since a must grow on such a sequence, its 2-component abundance tends to 1. The limiting fixed odd part C would satisfy `sigma*(C)/C=2`, impossible for an odd unitary-perfect integer. This is the same classical compactness argument, not a new finiteness method.

The five-charge budget yields only

\[
\#\{p\in P:5\mid p+1\}\le e-c\le e.
\]

It gives no bound on the number of rows with `v5(p+1)=0`. Consequently replacing the total component count by the number of charged rows is an invalid invocation of [SW]. Any hypothetical fixed-e sequence with unbounded a must have unbounded |P|, and hence unboundedly many pure rows; this is a necessary condition, not a contradiction.

S. W. Graham's primary 1989 paper was read in its six-page journal scan. It classifies unitary-perfect integers with squarefree odd part, giving 6, 60 and 87360. In the present two-source notation this directly covers e=1, while the literal H2 requires e>=41. Its prime-successor and leaf-path method is foundational background for the forest bounds, but its classification theorem cannot be applied to arbitrary fixed e. [G]

## 4. The S-unit scope distinction

The relevant primary Grieve–Wang statement is Theorem 1.2 of arXiv:1902.09109v2, internally dated 10 August 2021, published in Trans. AMS 373 (2020), 8095–8126. It requires fixed positive polynomial degrees, coprimality, a nonzero constant term in at least one polynomial, S-unit coordinates, and coefficient heights little-o of the maximum coordinate height. The fixed-character alternative is explicit in the proof at (3.35)–(3.36). [GW]

For distinct fixed prime bases 2 and 5, a nonzero fixed character has height at least the maximum of its nonzero coordinate-exponent contributions. If both coordinates have logarithmic heights comparable to the diverging scale, this rules out a little-o-height character. When a coordinate remains bounded, that argument fails. In the fixed-e comparison above the stronger obstacle (5) is exact same-base proportionality. These are separate failures of potential applications, not defects in the valid cross-source use of the published theorem.

General fixed-S S-unit finiteness results also require the prime support S to be fixed (or rank bounded in a suitably uniform formulation). Here ordinary prime labels in the pure part are allowed to escape, and their number is not bounded. The terms `p+1` are not {2,5}-units unless p is a leaf: their ordinary child factors must be retained. Eliminating those factors globally gives the already known source identity, not a new fixed-rank S-unit equation. No applicable external theorem supplying the missing ordinary-support or pure-row bound was located in this targeted search.

## 5. Current public-source checks and limits

The retrieved Erdős Problems #1052 entry still labels the full finiteness question open. Its displayed last-edit date is 28 September 2025, so this is a check of the retrieved public record rather than a claim of exhaustive literature coverage. [EP]

The primary arXiv record for Tom Maciejewski's `2605.20475` remains version 2, dated 24 May 2026. Its abstract expressly limits its conclusion to a bounded-box elimination and a finite frontier; it does not prove finiteness. Its auxiliary prime-set claims are not adopted here as new filters for the exact E target. [M]

The Hargrave v2 Zenodo record `24734755` could not be opened in this audit. Earlier archived reviews remain available, but a fresh full-version verification is not asserted. A secondary news report was used only to locate the record; its inaccurate expansion of S. W. Graham's name was not used as a technical source.

The previously pending arithmetic-helper workflow run `47716671746`, at head `22696925f5ea481adb167e605e5cd729ada8481c`, was observed `completed/success` by read-only GitHub retrieval. This does not formalize or certify Grieve–Wang, the main source-scale forest theorem, H2, or Erdős #1052. No new Lean invocation or remote mutation was performed by this reviewer.

`continuation_audit_fixed_e_check.py` independently verifies (2)–(6), (9), and the shifted gcd on the three known exact E controls `(2,1)`, `(6,1)`, `(18,4)`. These give four unordered same-e comparisons including diagonals, with one nonidentical pair and zero H2 examples. The exact-integer/Fraction script passes. These finite controls do not prove any general finiteness claim or the analytic theorem.

## 6. Immutable research sources read

| Input | Immutable reference | Role |
|---|---|---|
| Exact H2 | declaration blob `b9ea54b770ec502f2dc5884bfa3e4178546b9985` | Literal quantifiers and residues |
| Global 41 corollary | blob `9b00d4ca1e86c4c9a71f7ea67e71c291bd06cc15` | Full-E c<=1, no X bound |
| Source-boundary README | commit `1b0a0e1fb7ec9d204597d895021d791022cd223f`, blob `9e5c713246608adad1e371a5143c16eaaf57e3c6` | Earlier retained-boundary theorem |
| Source-scale phase proof | commit `a0e4cbe3f8b3bf0c1341fe39c6d46d36c7b01342`, blob `8d3f32d55123f3c0ab8ff220141968b92355ffab` | New pair theorem, normalized shifts |
| Common-core defect proof | commit `e3b246a146a636c761b9871c8e15ffaa22dd4554`, blob `6183af817abe906866896fb9758e2a2c5e240e5d` | Existing integer-defect identity, scope guards |
| Fixed-e applicability audit | blob `9ba0f90fb4c839ec5a1193fc69d18916571743a5` | Frozen five side and root consumption |
| Odd-a direct-root charge | blob `652d9ceabfa8fdd846d8c893754ab13c0fa8bf72` | Odd-a scope only |

This is a targeted continuity audit. It is not an assertion that every file in the research archive has been independently reproved.

## Primary bibliography

- [SW] M. V. Subbarao and L. J. Warren, *Unitary Perfect Numbers*, Canadian Mathematical Bulletin 9 (1966), 147–153, DOI [10.4153/CMB-1966-018-4](https://doi.org/10.4153/CMB-1966-018-4). [Publisher PDF](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/741FD190AF22FFAC67645BCB29324531/S000843950005267Xa.pdf/div-class-title-unitary-perfect-numbers-div.pdf).
- [G] S. W. Graham, *Unitary Perfect Numbers with Squarefree Odd Part*, Fibonacci Quarterly 27 (1989), 317–322. [Journal scan](https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf).
- [GW] Nathan Grieve and Julie Tzu-Yueh Wang, *Greatest common divisors with moving targets and consequences for linear recurrence sequences*, Trans. AMS 373 (2020), 8095–8126, DOI [10.1090/tran/8220](https://doi.org/10.1090/tran/8220). [Primary preprint](https://arxiv.org/pdf/1902.09109).
- [M] Tom Maciejewski, *Bounded-box reductions in the Subbarao-Warren problem for unitary perfect numbers*, [arXiv:2605.20475v2](https://arxiv.org/abs/2605.20475), 24 May 2026.
- [EP] T. F. Bloom, [Erdős Problem #1052](https://www.erdosproblems.com/1052), retrieved in this audit; full question shown open.

## Final assessment

The classical fixed-component theorems, the new distinct-base moving-gcd argument, and the exact common-core defect formulas are mutually consistent. They do not currently establish a bound on a for arbitrary fixed-e supports. Equations (3)–(9) make the residual precise: same-phase shifted sources are exactly proportional, and source-scale edit control requires a large common dyadic core together with an exponentially accurate abundance defect. Neither property follows merely from bounded X or fixed e.
