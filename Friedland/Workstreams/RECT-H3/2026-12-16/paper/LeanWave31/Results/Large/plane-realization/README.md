# Recovering an actual Jacobian relation and preserving full tangent cost

RealizeProjected30 works modulo all marked radial columns. A tuple in
the local planes whose weighted projection sum vanishes has a genuine
preimage in the kernel of the literal three-factor Jacobian: choose
a pair lift in each tangent, expand each third-coordinate sum in the
radial span, and use the negatives of those expansion coefficients as
the third velocities. This implication has no genericity hypothesis.
It does not turn an arbitrary tuple of local directions into a relation.

TransferCost30 transports local tangent cost w along the same equivariant
graph used to specialize all marks. This permits the full local intersection
dimension M to be used for the cap w = a+b−2−M even if fewer lifts are retained.
The motion plane and the intersection plane are not assumed equal.
This is not the unconditional final grid witness.
Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
and the modules in INPUT_SHA256 built on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
