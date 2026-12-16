# Lean-verified sharp-fee grid witnesses with no explicit width premise

Let \(4\le a\le b<c<(a-1)(b-1)\), with \(s=a-2,\ L=b+s,\ R=\lceil abc/(L+c)\rceil,\ E=ab-R\). Assume \(a\ge13\), \(E=2L+\delta\), \(\delta\ge1\), and
\[
a\delta(2s+\delta)<\bigl(4-(a(2b-\delta)\bmod4)\bigr)(2L+\delta).
\]
If either \(\delta\le2s+10\) or \(2(L\bmod\delta)\le2s+4+\delta\),
`RectangularH3.Wide29.Forest39.Fleet.Plain.charged_grid` gives the actual
`RectangularH3.GridSpan a b c R` on the original official integer grid.
There is no explicit bound on b, c, packet number, width or geometric
charge beyond these stated hypotheses.

`width` proves \(b\ge27\) and \(36\delta\le L\) from the fee. `length`
employs the strict ceiling upper inequality to get \(c\ge130\).
With \(n=R-2c\), `Invoice.charged` uses a residue-class lower bound on
any strict deficit to prove \(s\delta\le2n\). Set
\(h=\min(b+5,\lfloor L/\delta\rfloor)\). Then \(h\ge31\), so
\(c\le h\lfloor c/26\rfloor\). For `meter`, if \(h=b+5\),
\(s\delta\le2n\) and \(2c+n+2s+\delta=sb\) bound \(c\) by \(nh\).
Otherwise write \(L=\delta h+r\). The stated disjunction yields
\(sr\le s^2+2s+\delta+n\). Together with the same two identities and
inequalities this gives \(c\le nh\). `Fleet.pay` uses the already
checked family of actual seven-row charts and the two-axis lift; it
joins their physical tangent data at the same ambient rank before
applying the literal integer-grid lemma. No local-chart hypothesis is
exported to the terminal.

This result does not assert that every strict H3 triple satisfies the
fee or residual conditions. The accompanying mixed packet research
separately addresses the failure of the unit-only route.
