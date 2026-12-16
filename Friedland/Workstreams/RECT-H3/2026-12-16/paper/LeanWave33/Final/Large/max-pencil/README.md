# A maximal genuine word and its first-order pencil

WordMaxPencil32 proves two ingredients, without assuming that a generic
kernel basis or a generic section's span is preserved by perturbations.
For a polynomial pencil A+tB of rank at most rank(A) everywhere, the
existing polynomial jet lemma shows that B maps ker(A) into im(A).
Thus after any quotient killing im(A), all the columns of B are obtained
from the columns of A by one common linear map.

Separately, under strict format and failure of the actual tangent
Jacobian, there is a single equivariant polynomial kernel word of
positive projected dimension H < E on a common open, maximal not just
for the chosen word but among all such words at all marks. Applying
the pencil simultaneously to all projected genuine relations and
charging the gauges are separate steps, not claimed here.
Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
and the modules in INPUT_SHA256 built on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
