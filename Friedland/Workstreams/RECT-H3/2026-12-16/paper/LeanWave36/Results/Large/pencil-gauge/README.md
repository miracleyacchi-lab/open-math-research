# The genuine kernel inside the compatible space

Every projected genuine kernel vector is compatible with the very same
maximal single word. Indeed the orbit interpolation theorem extends
u+t*v at the given freely moving mark to an equivariant polynomial
kernel word, hence global maximality controls this pencil for all t.
The quotient pencil derivative then factors through the single-word
span. Projecting loses at most two scalar gauges per label: the proof
reads two entries at a nonzero radial coordinate, uses exact radial
transversality at the label, then recovers the third velocities using
independence of the radial marks. No equality between the span of one
word and that of all kernel words is asserted. The cost inequality
requires the separate application of generic openness.
Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
and the modules in INPUT_SHA256 built on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
