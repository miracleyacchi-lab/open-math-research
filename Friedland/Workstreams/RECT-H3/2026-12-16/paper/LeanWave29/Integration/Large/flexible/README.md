# Partial rectangular selections without a divisibility hypothesis

PaddedSelection28 keeps H + rho lifts from an available H + P, allowing
rho <= P. The quotient rank at each retained label uses *all* directions
of its original group, including discarded ones. FlexiblePlane28 applies
the result to the genuine addition matrix: p <= a, p+d <= b and
H+rho <= p*d now replace equality. The true-space dimension is r+H.
In particular genuine_obstruction28 derives from any strict grid failure
an H in (0,E) for which PlaneTest28 fails at d=1, and at any d witnessed
by generic actual owner motion. No numerical coverage is assumed in
that implication; coverage is still needed for a theorem of full span.
The conclusion is not unconditional H3.

Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474, with
the modules of INPUT_SHA256 built on LEAN_PATH. Reproduce using
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
