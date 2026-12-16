# Genuine motion modulo all marked radials

For any strict format we prove r-1 ≤ (a-1)(b-1) and project both
pair factors away from a label by two-by-two minors. The resulting
pair coordinates for the other labels are arbitrary: the eliminated
pair can be set to the two coordinate pivots. Thus the generic radial
surjectivity theorem pulls back along this specific polynomial map.

The corresponding linear screen annihilates the chosen pair tangent
and sends every other radial to a linearly independent family.
Transverse28 proves that each pair tangent therefore intersects the
**total** radial span exactly in its own radial line. FullActive28
upgrades every_label28 simultaneously for all labels. Grid failure
forces genuine contact outside the full radial span at every label
and hence dim(trueSpace28) > r, on one common principal open.
Conversely, exclusion of such motion at even one label on a generic
open gives the exact bounded grid conclusion (grid_of_no_motion28).
This does not assert joint independence of contacts at distinct labels
or prove that motion is excluded.

Replay with Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
including Mathlib.Algebra.MvPolynomial.PDeriv and Monad, and imports as
in INPUT_SHA256 on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
