# Failure forces genuine pair motion at each label

On every strict format, failure of the grid conclusion SpanAt forces the
kernel of the literal addition Jacobian to have dimension > 2r at every
point (JacobianDefect28). At radially independent pair marks, if all
pair components were radial, two pivot velocities per label would inject
that kernel into dimension 2r: vanishing pivots force the radial multiples
and both velocities to vanish, and independence kills the third velocities.
RealRelation28 therefore produces a true nonradial kernel component.

EveryLabel28 extends one such relation from a maximum-rank point via
section_at_max28, maintains nonradiality by a nonzero polynomial 2-by-2
minor and transports by relabelling. Taking a finite intersection,
every_label28 gives one generic open on which *every* label has such a
component. Relations at distinct labels may differ; at this stage the
nonmembership is relative to the label's own radial line, not the full
radial span. This is a necessary consequence of failure, not a proof of
SpanAt or an assertion of independence across several labels.

Replay with Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
including Mathlib.Algebra.MvPolynomial.PDeriv and Monad, and imports as
in INPUT_SHA256 on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
