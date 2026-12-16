# Direct obstruction exit on the literal Jacobian

ActualJacobian28 proves equivalence to ComplexSpan with the exact
rank-one addition matrix, on three free marked factors. Its full kernel
is transported by simultaneous relabelling. Define S to be the span of
all marked radials plus all the **individual** pair components, one label
at a time, of the genuine kernel vectors. TrueContact28 proves genericity
is unnecessary for the relabelling of this space. No comparison to an
independently chosen contact plane is made.

ChartInverse28 derives simultaneous polynomial presentations for both
kernel and image of any polynomial matrix by clearing one maximal-rank
compression. At a common generic point apply this first to the actual
addition Jacobian, and then to the generating matrix of S. TrueEquations28
therefore gives polynomial annihilator equations, without assuming this
algebraic presentation as a geometric hypothesis.

TrueExit28 now proves no_true_contacts28. Under the explicit numerical
PointTest with side conditions and the integer multiplicity bound,
there cannot generically be dimension r+H for this S together with H+ρ
independent genuine selected pair contacts modulo the selected radials.
The contacts may in particular be chosen among the components of
arbitrary actual kernel vectors by true_witness28. There is no hypothesis
of motion, symmetry, regular frames, outside coefficients, selected
equations or ambient subspace choice in this statement.

The S just defined is canonical for the *whole tangent kernel*. It is
not asserted to equal the paper's sum of contact radicals for a chosen
conormal. The numerical hypotheses must be checked for its own actual H;
no paper estimate for a larger space can be used without comparison.
Producing sufficiently many independent contacts and establishing the
numerical test in every required format remain open. No global H3 or
checker acceptance is claimed.

Replay with Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
including Mathlib.Algebra.MvPolynomial.PDeriv and Monad, and imports as
in INPUT_SHA256 on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
