# Actual integer-grid witnesses from ordered nonuniform stars

`grid_of_ordered_star_slices110` is a **geometry theorem**, not an
arithmetic success flag. It outputs the literal `GridSpan a b c r`
with the three integer factors chosen before the arbitrary tensor.
It needs no generic-position hypothesis, original rank matrix,
or asserted row provenance. It does need a finite route and enough
distinct cells in an explicitly specified local coordinate layout.
It does not assert that the required certificates always exist in
ThirdThinBeyondMatching109.

## Exact input

* Each third-axis slice k owns `t k` physical labels, encoded by one
  injection `slot : (Σ k, Fin (t k)) ↪ Fin r`. Not all labels need
  be assigned, and the counts need not be equal.
* Each receiver k has a list of `n k` distinct exterior labels
  `source k`. Labels may occur again in another receiver's list.
  The global physical labels, source-side colors, and destinations
  never change with the receiver chart.
* `S₀ k` is a finite set of selected pairs of this list. Each selected
  pair must come from one source owner group; a pair of equal indices
  supplies the ordinary evaluation row. For each pair of distinct
  indices, the earlier **physical label** under a single injective
  global natural order must have chosen receiver k. Different labels
  of one owner group can have different receivers.
* `α k, β k` place the visible sides of source labels in the complements
  of the t owned rows and columns. Either side's coordinates may repeat.
  Only the composite position
  `(α k q.1, β k q.2)` must be injective on the selected pair set.
* Require `t k≤a,b` and
  `(a-t k)*(b-t k)-(S₀ k).card ≤ r-(t k+n k)` for every k.
  Disjoint embeddings establish that `t k+n k≤r`. This budget pays
  unused local complement cells by actual untouched labels. It is
  not a condition asserting global or tangent rank.

## Proof

1. The local polynomial block is made of the two tangent arms of
   the owner labels, all ordinary radial products, and precisely the
   selected crossed products. Specialize owner marks to the first t
   basis rows and columns. Specialize source marks to α and β.
   Distinct selected cells then give coordinate columns. The
   complement admits an injection into labels other than the owned
   and selected source labels by the stated cardinality inequality.
   Specialize those labels to finish the coordinate rank witness.
2. Each slice determinant lives in the **same polynomial variables**
   indexed by every physical label's two other factors. The checked
   `Contact.simultaneous_surjective` theorem chooses one tuple that
   works for every slice. Local examples of marks are not jointly
   assumed to agree.
3. Start the first factors as their owner-axis vectors. In one
   common family let label i have radial velocity
   `ρ^(order i) · axis(dest i)`. Two labels in the same owner group
   give the actual crossed tangent row of `crossed_in_radial`.
   Dividing it by the difference of its two powers and taking the
   punctured limit gives the earlier label's destination, by
   `Packet.secant_left` and `Packet.secant_swap`. A diagonal pair
   already exists as an ordinary radial row. All these rows belong
   to a **single** limit of genuine radial spaces; the proof does
   not choose a different family by requested row.
4. The common full-rank blocks span every slice of that space.
   The existing finite-dimensional open-rank lemma reverses the limit
   in ρ and the original radial degeneration. The bounded-grid
   interpolation and literal axis reorder then give GridSpan.

## Scope and closest paper seam

`grid_of_sparse_nonuniform_slices110` is the simpler optional variant:
one destination per whole owner group and no repeated side coordinates.
It already allows nonuniform counts and multiple donors per receiving
slice, but is strictly more conservative. If every receiver needs a
positive crossed contribution and there are c owners with one
destination each, all c receivers must get exactly one group. This
is why applying that variant to a balanced u/u+1 roster does **not**
close the earlier Family B obstruction. The ordered-star variant
removes the whole-group routing restriction; it does not assert an
actual suitable rank construction on Family B.

The paper G31 ordinary unsplit stars use the same earlier-label
semantics. The exact remaining work to use this result there is to
construct one physical owner roster, order, destination and marked layout
from the paper’s allocation (or prove the required local rank without
a coordinate layout). The G29 scalar overlap argument may be less
restrictive than coordinate-cell disjointness. Do not silently
substitute it for the layout hypothesis. The paired/mixed stars using
a sum of two target axes are another separate seam: their common
projected block rank must be proved jointly and does not follow from
the independent-slice condition here. No G31 case is declared closed
by this interface alone.

## Verification

Lean 4.33.1 / Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`.
`IMPORTS.tsv` records direct inherited project dependencies verified
against the pinned Git tree
`2117b20158b2beeddd07840bb55528ef135f343a`. Existing dependencies
were reused, not rebuilt. No finite point roster, donor masks,
or large enumeration was generated.

| Module | Build s | Peak KiB | Replay s | Peak KiB |
|---|---:|---:|---:|---:|
| NonUniformSliceLocal110 | 3.380 | 2,354,648 | 11.059 | 2,065,732 |
| NonUniformSliceLayout110 | 3.292 | 2,353,828 | 10.230 | 2,066,068 |
| NonUniformOrderedStars110 | 4.008 | 3,060,612 | 11.095 | 2,667,524 |
| Optional NonUniformSliceRadial110 | 3.780 | 3,060,972 | 11.152 | 2,666,920 |

The required three-module path sums to 10.680 s build and 32.384 s
replay, excluding queue time and all reused modules. Both actual
GridSpan declarations have only `propext`, `Classical.choice`,
`Quot.sound`. This per-module replay is not official submission validation.

With the pinned prebuilt dependencies on LEAN_PATH:

```bash
set -eu
mkdir -p obj
export LEAN_PATH="$PWD/obj:$LEAN_PATH"
for m in NonUniformSliceLocal110 NonUniformSliceLayout110 NonUniformOrderedStars110 NonUniformSliceRadial110; do
  lean -j1 -M3350 -DwarningAsError=true --root=src -o "obj/$m.olean" "src/$m.lean"
  leanchecker -v "$m"
done
```
