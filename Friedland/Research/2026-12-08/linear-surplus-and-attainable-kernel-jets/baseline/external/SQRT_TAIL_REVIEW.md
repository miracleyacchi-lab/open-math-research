# Independent audit of the exact square-root tail and opposite-parity bands

Review date: 2026-12-08 JST.

## Verdict and exact version

PASS as a mathematical audit relative to the stated detector, unrestricted
stacking, and exact width-one-border inputs. No incorrect ceiling carry,
asymptotic coefficient, interval endpoint, or quantifier change was found.

The source was not edited by this reviewer. An initially implicit target
remainder identity was reported to the author as a clarification; the author
added it. This review covers the resulting final version:

- Source: round3/root/SQRT_TAIL_AND_BORDER_BANDS.md
- SHA-256: 52f0cee8e81bf45f893e372c8bc79182d56267eee055ec21c27fefb0e448aca2
- Length: 264 lines.

This is a proof audit, not Lean verification. The root agent separately
implements arithmetic controls; their finite output is not used as a
substitute for the identities and inequalities proved here.

## 1. Sources and dependency pins

| Source | SHA-256 |
|---|---|
| round3/geometry/SQRT_SURPLUS_UNIVERSAL_DETECTORS.md | 349774b13813980149ed276519bf1f03bdb2f5e625d968ba4baea775b562efd8 |
| next_round/root/OPENNESS_TRANSFER.md | 3cd5d352547d86fdd30fbabe4875781961968d31e664e491288cb84d0cbbcb24 |
| next_round/bands/sources/EXACT_BORDERS.md | a5eb60b236efcd86e2a674e17c83bea59e28827231a3f2ae32d46b04c1ad40a0 |
| next_round/bands/MAXIMAL_SURPLUS_TAIL_COROLLARY.md | 5a05b62b4585bb728d43ea3e2e53a926a70176f0a14455073102a1aab5f8db61 |
| next_round/root/PARENT_QUANTIFIERS_AND_GRID.md | a50e7b5fb6c4b9268a542b2db368198213a7465256b40c6e029ec1be5f92c2b4 |

The new detector source was separately reviewed in SQRT_GEOMETRY_REVIEW.md.
The exact-border input is used only through its width-one theorem and its
common-parameter gluing statement; this audit does not claim a fresh replay
of every finite certificate in the older border archive.

## 2. Threshold normalization

With \(a=2s+1\), \(C=a(a-2)^2\), and
\[
Z(g)=as^2-\frac{a+g}{4}(a+2s-2),
\]
the identity
\[
4Z(g)=C-g(2a-3)
\]
is exact. Indeed \(a+2s-2=2a-3\), and
\(4s^2-(2a-3)=(a-2)^2\).

It follows that
\[
s+\frac{2Z(g)}g=\frac{C}{2g}-\frac{a-2}{2}=\Theta(g).
\]
Therefore
\[
M(g)=s+2\left\lceil Z(g)/g\right\rceil
\]
is exactly the least integer of parity \(s\) at least \(\Theta(g)\).
There is no rounding to an unrestricted integer followed by a second,
potentially inconsistent parity adjustment. Precisely,
\[
0\le M(g)-\Theta(g)<2.
\]

For \(g\le G\), \(\Theta(g)\ge\Theta(G)\), and rounding within the same
parity preserves \(M(g)\ge M(G)\). This monotonicity is used correctly in
the later sub-band statement.

## 3. Every critical carry is handled

For \(m=s+2q\), set \(r=R_a(m)\), \(k=r-aq\),
\(\gamma=4k-a\), \(D=a+2m-2\), and \(\sigma=rD-am^2\).
Then \(D=4q+2a-3\), and direct expansion gives
\[
4am^2-a(4q+1)D=a(a-2)^2=C.
\]
Consequently
\[
\gamma D=C+4\sigma,\qquad0\le\sigma<D.
\]
Since \(C,D>0\),
\[
0<\frac CD\le\gamma<\frac CD+4,\qquad
\gamma\equiv-a\pmod4.
\]
This proves the exact smallest-positive-residue characterization, including
the case \(C/D\) is itself an admissible integer.

If \(m\ge M(G)\), then \(D\ge C/G\), so this current \(\gamma\) is at most
\(G\). The proof uses the detector for that current remainder.
It does not assume \(\gamma=G\) at every later width, and it does not
continue a fixed point count after a ceiling transition.

The point count \(k=(a+\gamma)/4\) is a positive integer. The new geometric
range supplies its expected-core hypotheses. Also,
\[
q\gamma-Z(\gamma)
=\frac{\gamma(4q+2a-3)-C}{4}
=\sigma\ge0.
\]
Thus the expected-core stack closes with exactly
\(aq+k=R_a(m)\) points. There is no need to delete an unused point from
a larger-rank construction.

## 4. Square-root coefficient and explicit upper bound

For \(\rho\ge32\), the largest integer \(t\) with \(t(t-1)<\rho\) is at
least six. If \(t=6\), the linear constraint is \(31<\rho\), which holds.
If \(t\ge7\),
\[
\rho\ge t(t-1)+1>3t+13,
\]
because the difference is \(t^2-4t-12=(t-6)(t+2)>0\).
The claim that the quadratic cap controls this range is therefore correct.

Hence
\[
G=\rho+\sqrt{\rho}+O(1)
=\frac a2+\sqrt{\frac a2}+O(1).
\]
The important denominator is \(2G\), so
\[
2G=a+\sqrt{2a}+O(1).
\]
Using \(C=a^3-4a^2+4a\),
\[
\frac{C}{2G}
=a^2-\sqrt2\,a^{3/2}+O(a).
\]
Subtracting \((a-2)/2\) and adding less than two for parity rounding
does not change the \(a^{3/2}\) coefficient. Thus the stated
\[
M(G)=a^2-\sqrt2\,a^{3/2}+O(a)
\]
has the correct coefficient and applies to the specified one-parity tail.

For the explicit bound, the quadratic maximum satisfies
\(T_\rho>\sqrt{\rho}-1\). The modulo-four loss is at most three, giving
\[
2G>2\rho+2\sqrt{\rho}-8
=a+\sqrt{2a-6}-11.
\]
This denominator is positive for the stated odd \(a\ge67\). Combining its
strict inequality with \(M(G)<\Theta(G)+2\) proves (10) with the displayed
strict sign.

The first strict cap improvement at \(a=57\) is consistent with the exact
cap and congruence: for \(a=49,51,53,55\) the rounded cap is the old cap,
whereas \(a=57\) has \(\rho=27,T=4,G=31\) instead of \(27\).
The numerical table is an evaluation of these formulas; the proof does
not depend on treating those values as a sample of an unproved pattern.

## 5. The uniform source-width bound \(q>s^2\)

For any source width \(u=s+2q\ge M(G)\),
\[
q\ge\frac{Z(G)}G
=\frac{C}{4G}-\frac{2a-3}{4}.
\]
The geometric theorem gives \(G<3a/5\), so
\[
\frac{Z(G)}G>
\frac{5(a-2)^2}{12}-\frac{2a-3}{4}.
\]
The difference between this final expression and \(s^2\) is exactly
\[
\frac{a^2-10a+13}{6}>0\qquad(a\ge49).
\]
Thus (12) is valid with strict \(q>s^2\), at the initial source and after
every carry. In particular, \(u=s+2q>a\), so the inherited border theorem's
ordering hypothesis \(a\le u\) is satisfied.

The denominator implication is also exact:
\[
D_u=4s+4q-1>4s+4s^2-1=a^2-2.
\]

## 6. Exact opposite-parity condition and width-one gluing

If \(m\not\equiv s\pmod2\) and \(m\ge M(G)\), the fact that \(M(G)\)
has parity \(s\) implies \(m\ge M(G)+1\). Therefore its predecessor
\(u=m-1\) lies in the proved source tail, with no missing initial width.

For \(l=s+1\), the inherited width-one theorem requires
\(1\le l\le a\le u\) and
\[
2r\ge(a-l)(2u-l+1)=s(2u-s).
\]
The range conditions hold, and the excess is precisely
\[
2(aq+k)-s(2(s+2q)-s)=2q+2k-s^2>0.
\]
The previous span and the border are nonempty rank opens on a common
irreducible space of old factors and added factors. Their intersection
therefore gives a single compatible actual configuration.

The new configuration has \(r+l\) points. The theorem imposes exactly
\[
R_a(m)-R_a(u)=s+1=l,
\]
so that \(r+l=R_a(m)\). It makes no claim that the same border can be
used at critical count when the increment is only \(s\).

The real increment identity is correct:
\[
\frac{a(u+1)^2}{D_u+2}-\frac{au^2}{D_u}
=\frac a2-\frac{C}{2D_u(D_u+2)}.
\]
Since \(D_u>a^2-2\) and \(C<(a^2-2)a^2\), it lies strictly in
\((s,s+1)\). Taking ceilings can therefore yield only \(s\) or \(s+1\),
including when either real rank value is an integer.

Let \(g\) be the source remainder and \(g'\) the target remainder, using
the same \(q\):
\[
g=4(R_a(u)-aq)-a,\qquad
g'=4(R_a(m)-aq)-3a.
\]
Then
\[
g'-g=4(R_a(m)-R_a(u))-2a,
\]
which is \(+2\) for the larger increment and \(-2\) for the smaller one.

The final source explicitly includes the target identity
\[
g'(a+2m-2)=C+4\sigma_m,\qquad g'\equiv a\pmod4.
\]
It follows by the same expansion with \(m=s+1+2q\).
This establishes the target's smallest-residue characterization without
assuming it from the source parity.

## 7. The contiguous band (15), including its endpoints

Fix an admissible \(2<g\le G\). The upper expression
\(\Theta(g-2)\) uses the explicit positive-real formula for \(\Theta\);
it does not assert the availability of a \(\nu=1\) detector at \(g-2\),
which has the opposite residue.

For an integer \(m\) satisfying
\[
M(g)\le m<\Theta(g-2),
\]
the parity-\(s\) case follows from \(M(g)\ge M(G)\).

For the other parity, \(u=m-1\ge M(g)\). Let \(h\) be the source's
current remainder and \(h'\) the target's. The lower bound on \(u\)
gives \(h\le g\). The strict upper bound on \(m\) gives
\[
\frac{C}{a+2m-2}>g-2.
\]
The target residue is the one containing \(g-2\) and \(g+2\), so the
target identity implies \(h'\ge g+2\). From the increment alternatives,
\(h'=h\pm2\), and hence
\[
g+2\le h'\le h+2\le g+2.
\]
Equality is forced throughout:
\(h=g,\ h'=g+2\), and the increment is \(s+1\).
The exact border is therefore available at the target critical count.

The upper inequality must be strict as written. If an opposite-parity
integer attains \(m=\Theta(g-2)\), its target ratio equals \(g-2\), so
the above argument can no longer force \(h'\ge g+2\).
There is no off-by-one extension in the statement.
The lower endpoint is an already proved parity-\(s\) width.
An empty real/integer interval would simply add no formats.

## 8. Retained both-parity result and the gap

The old cap \(G_3\) has the target residue \(a\pmod4\), while
\(G_*=G_3+2\) has the source residue \(-a\pmod4\).
The frozen theorem at \(M(G_*)\) is therefore reused with its original
parity conventions. The new cap is at least the old source cap, so this
does not weaken any previous result.

The additional width-one theorem closes only the larger-increment case.
A target with smaller increment and \(g'=g-2>G_3\) remains outside these
arguments. The source correctly keeps this gap visible and does not use
fixed-width openness to supply the additional \(2a\) strip columns of a
\(\nu=3\) core.

## 9. Preservation of the original bounded-factor statement

The definition of Spans chooses all factors before the represented tensor.
Core stacking and width-one gluing produce fixed factors and full
surjectivity of the original tangent matrix, at exactly \(R_a(m)\) points.

The final finite-grid bridge correctly uses a single nonzero square minor
of that original matrix, not a product of every auxiliary determinant.
With \(N=am^2\), each entry is a product of two factor coordinates, so
the selected determinant has total degree at most \(2N\) and individual
degrees at most \(2N\). The elementary grid lemma gives one fixed
factor tuple in \(\{0,\ldots,2N\}\) at which this determinant is nonzero.

Accordingly the final order is
\[
\exists x,y,z\in\operatorname{Fin}(2N+1)\quad
\forall T\quad\exists u,v,w,
\]
with the original three-arm identity.
All auxiliary rank-open intersections precede this step.
No tensor-dependent original factors, enlarged finite grid, or extra
marked point are introduced.

The result remains a theorem for the exact new tail and bands together
with the retained old ranges. It does not establish the full parent for
every admissible smaller width, and the written argument has not been
converted into a Lean kernel proof.

