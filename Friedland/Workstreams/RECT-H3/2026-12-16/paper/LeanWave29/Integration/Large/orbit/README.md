# No equivariance or rationality assumption on the chosen contacts

OrbitPolynomial28 interpolates a delta polynomial on a finite free orbit.
The full list of independent radial products at the chosen specialization
guarantees a free orbit for outsider relabelling. StableOrbit28 averages
each tangent velocity over the orbit with this shared weight. The
averaging fixes the chosen specialization exactly. Since the selected
labels remain fixed, taking pair-tangent lifts commutes with averaging.

LiftsOpen28 proves that independence modulo selected radials persists
on a principal open, by the augmented-matrix rank at a single independent
witness. Symmetrize28 uses this open and the weighted orbit to obtain
equivariant velocities when only S is generically stable; individual
lifts or chosen coordinates need not be equivariant. All membership
conditions are imposed on a common open.

ArbitraryLifts28 combines this with the maximal-rank lifting argument
(PolynomialPair28). In **no_contacts28** the contact vectors are only
required to exist pointwise. No prior choice of polynomial, rational or
even continuous contact lifts, outside coefficients or motion is needed.

Precisely what remains: a polynomial equation family defining S,
generic invariance of its kernel under outsider relabelling, dimension
r+H and containment of all radials, and pointwise H+ρ genuine contact
vectors at the prescribed non-outsider labels independently projected
modulo selected radials. The integer multiplicity budget, PointTest
and its side conditions must also hold. No assertion is made that these
conditions follow from every possible defect of H3.

Replay with Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
including Mathlib.Algebra.MvPolynomial.PDeriv, imports as in INPUT_SHA256 on
LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
