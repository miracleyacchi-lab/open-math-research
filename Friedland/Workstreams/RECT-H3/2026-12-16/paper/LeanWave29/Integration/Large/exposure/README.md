# Moving-plane exposure for TORUS §1.1

FreeColumns28 puts a moving polynomial column space in kernel form.
At a good point a given spanning family still spans its quotient; take
a subfamily of the required size there. Polynomial independence then
holds on a common open. The chosen moving plane need not be independent
of the spanning family.

SelectedY28 applies this to a marked second vector and d chosen
second velocities. With b ≤ r and s+d+1 ≤ b it exposes s *other*
labels independent modulo this varying space. OwnerMotion28 starts
from d actual kernel components independent modulo the owner's line,
extends them by maximum-rank sections, and preserves this independence
using the polynomial open. ReindexOwners28 moves the exposed list to
any desired one, and intersects the opens for the p owners. With
p+d ≤ b, it yields simultaneous_owners28. The d=1 premise is forced by
any strict failure via one_owner28; higher d still requires one generic
owner with d independent movements. The result is simultaneous
exposure, not yet joint independence of the entire family of lifts.

Replay with Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
including Mathlib.Algebra.MvPolynomial.PDeriv and Monad, and imports as
in INPUT_SHA256 on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
