# Independent review of the exact linear-surplus critical tail

2026-12-08 JST. Reviewer: `/root/linear_surplus_ferrers`.

**Verdict: PASS for the stated mathematical corollary and its exact
arithmetic controls.** This is an independent review of the root-authored
arithmetic note, not a Lean verification or a claim that the complete
assigned Friedland parent has been settled.

## 1. Exact reviewed versions

| File | SHA-256 |
|---|---|
| `round4/root/LINEAR_CRITICAL_TAIL.md` | `8652977e170c8fc176a722b74412bd2713afc76aaf4a8554d6d8308dc932b4fe` |
| `round4/root/check_linear_tail.py` | `ac9588660a7d73ad5f462fd7d14b429cbcd6f313dfceaec5f81584ab3dfc9344` |
| `round4/root/LINEAR_TAIL_CHECKS.json` | `d7b07bdc50b89a12d84ce712d8eb2b7d3a1c3deb529badb0f0a684e48179c701` |

The geometric dependency is
`round4/ferrers/LINEAR_SURPLUS_UNIVERSAL_DETECTORS.md`, SHA-256
`8b800b1d2e90d8be0b6f632a740c5cc59a79c48e545e0ac0066f434bb079c9ef`.
The reviewer authored that geometric input; the independent object of this
review is the root-authored critical-tail deduction. The root separately
reviewed the geometric input.

The review read the complete arithmetic note and checker, independently
derived the identities and bounds below, and executed the checker. No root
proof or checker was edited by the reviewer. One array-type notation issue
was reported to the root and corrected there before taking these hashes.

## 2. Maximum admissible cap and exact ceiling carries

Writing \(g=4k-a\), the inequality \(5g\le3a\) is precisely
\(20k\le8a\). Thus

\[
G=4\lfloor2a/5\rfloor-a
\]

is exactly the largest integer of residue \(-a\pmod4\) in the
geometrically proved range. It is positive for every odd \(a\ge97\).
Equality \(5G=3a\) is allowed; its first reserve is \(\delta=G\),
not a negative or missing reserve.

For \(m=s+2q\), \(r=\lceil am^2/D\rceil\),
\(D=a+2m-2\), \(k=r-aq\), and \(\gamma=4k-a\), direct expansion
gives

\[
\gamma D-4(rD-am^2)
=a\{4m^2-(4q+1)D\}=a(a-2)^2=C.
\]

The critical ceiling gives \(0\le\sigma=rD-am^2<D\), so
\(C/D\le\gamma<C/D+4\). Together with its residue, this makes
\(\gamma\) the smallest residue-\(-a\) integer at least \(C/D\).
It is positive. The proof therefore tracks every ceiling carry by changing
the actual detector remainder; it never discards a surplus point.

The identity

\[
4Z(g)=C-g(2a-3),\qquad
s+2Z(g)/g=C/(2g)-(a-2)/2=\Theta(g)
\]

shows that \(M(g)=s+2\lceil Z(g)/g\rceil\) is exactly the first
integer of parity \(s\) at least \(\Theta(g)\). Consequently
\(m\ge M(G)\) implies \(D\ge C/G\) and hence
\(0<\gamma\le G\). Finally

\[
q\gamma-Z(\gamma)
=r(a+2m-2)-am^2=\sigma\ge0
\]

is exact. With the stated geometric detector and frozen reconstruction
inputs, the number of head blocks therefore exhausts the core conormal at
exactly the critical point count.

## 3. Leading coefficient and explicit polynomial bound

Let \(r_5=2a\bmod5\), with \(0\le r_5\le4\). Then
\(G=(3a-4r_5)/5\), and
\(2G\ge(6a-32)/5>0\). Parity rounding adds strictly less than two.
Both the direction and strictness of the displayed upper bound are
therefore correct:

\[
M(G)<\frac{5a(a-2)^2}{6a-32}-\frac{a-2}{2}+2.
\]

Independent polynomial division gives exactly

\[
\frac{5a(a-2)^2}{6a-32}-\frac{a-2}{2}
=\frac56a^2+\frac{11}{18}a+\frac{277}{27}
 +\frac{4000}{27(3a-16)}.
\]

The last two terms sum to less than \(11\) if and only if \(a>72\).
Thus the explicit sufficient polynomial threshold with constant \(13\)
is valid throughout the theorem's range. Since \(G=3a/5+O(1)\), the
exact threshold has leading term \(5a^2/6+O(a)\). No assertion that this
is an optimal threshold is made or needed.

## 4. Opposite parity, border budget, and strict interval endpoints

At an opposite-parity width \(m\ge M(G)\), the source
\(u=m-1\) has parity \(s\) and still satisfies \(u\ge M(G)\).
The claimed estimate for its block count is valid:

\[
q\ge Z(G)/G\ge5(a-2)^2/12-(2a-3)/4>s^2,
\]

because the difference between the last lower bound and \(s^2\) is
\((a^2-10a+13)/6>0\). With \(l=s+1\), the frozen width-one border
inequality has exact positive excess

\[
2r-(a-l)(2u-l+1)=2r-s(2u-s)=2q+2k-s^2>0.
\]

The unrounded critical difference is

\[
\frac{a(u+1)^2}{D_u+2}-\frac{au^2}{D_u}
=\frac a2-\frac{C}{2D_u(D_u+2)}\in(s,s+1).
\]

Here \(q>s^2\) gives \(D_u>a^2-2\), which is more than sufficient
for the strict lower bound. Hence the two possible integer critical
increments are exactly among \(s,s+1\). If the larger occurs, the
border uses exactly the target critical point count.

For \(2<g\le G\) in the admissible residue class, an opposite-parity
width in \(M(g)\le m<\Theta(g-2)\) has \(\nu=3\) remainder
strictly greater than \(g-2\). That remainder has residue \(a\),
so it is at least \(g+2\). The source remainder is at most \(g\),
while the two possible increments change it by \(-2\) or \(+2\).
Thus the source must be \(g\), the target \(g+2\), and the increment
must be \(s+1\). This proves the claimed interval for both parities.

The integer upper endpoint is correctly
\(\lceil\Theta(g-2)\rceil-1\), including when \(\Theta(g-2)\)
is itself integral. Replacing the strict upper inequality by a non-strict
one would be unjustified. The note retains the strict endpoint.

## 5. Original grid and quantifier order

A nonzero \(N\)-square minor of the **original** tangent matrix has
degree at most \(2N\) in every factor coordinate, because each entry
is a product of two such coordinates. A nonzero polynomial with those
individual degree bounds cannot vanish on the entire grid
\(\{0,\ldots,2N\}^v\). Thus interpolation supplies a single fixed
triple of factor arrays on the required grid.

The corrected note now types those arrays explicitly as

\[
x:\operatorname{Fin}(r)\to\operatorname{Fin}(a)
\to\operatorname{Fin}(2N+1),\qquad
y,z:\operatorname{Fin}(r)\to\operatorname{Fin}(m)
\to\operatorname{Fin}(2N+1).
\]

They are chosen before \(\forall T\); only the complex coefficient
arrays \(u,v,w\) depend on \(T\). The original three arms and exact
critical \(r\) are retained. Using one original minor, rather than a
product of auxiliary rank determinants, is essential to the stated grid
size and is done correctly.

## 6. Executed finite controls and caveats

Command executed successfully:

```text
python round4/root/check_linear_tail.py
```

The exact integer/rational report is `PASS`, with:

* 1,456 odd first dimensions;
* 17,967 admissible cap levels;
* 89,835 threshold and carry samples;
* 137,928 interval samples;
* 290 equality cases \(5G=3a\).

The reported table values and top interval endpoints agree with these
controls. All cap levels are checked through \(a=301\); larger listed
dimensions use specified extreme and middle cap levels. This is explicitly
a finite check, not exhaustive testing of every dimension or every width.

The theorem gives a complete tail for parity \(s\), plus the stated
opposite-parity intervals and larger-increment cases. It does not prove a
complete both-parity \(5a^2/6+O(a)\) tail. The smaller-increment cases
beyond the retained \(\nu=3\) cap, and smaller widths for unbounded odd
\(a\), remain outside this corollary. The note states these limitations.
Its use of expected-core rank, unrestricted deformation, border gluing,
and common-parameter nonempty opens remains tied to the frozen source
proofs. This arithmetic review does not replace those geometric inputs.

## 7. Formatting-only dependency update

The geometric dependency's hash was updated after replacing one literal
carriage return followed by `m odd` with the literal LaTeX command
`\mathrm{odd}` in the odd-s indicator. Reversing exactly that replacement
recovers the previously reviewed source hash, confirming that no other
source bytes changed. The corrected source contains no carriage returns.
The formula, argument, and checker are unchanged; no mathematical test
rerun was needed. This review is frozen at the updated dependency hash.
