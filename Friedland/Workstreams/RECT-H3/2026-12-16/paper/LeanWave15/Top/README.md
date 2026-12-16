# Rectangular H3: endpoint reduction and ordered-products cut bound

Fixed manuscript: `406860f29b06ae98dba887dbedf753496ea0803d` →
`fc29f194675232a073a87817aef5ecbf99bffc40` (TWENTYFIVE) →
`58927f725f961e631b70391e5c009c50cb93fe14`
(`fortyeight-and-hall-windows/FORTYEIGHT.md`, especially §3).
The underlying joint list argument is in MIXED_GROWTH §4 at
`b505b83240697dd4a9fd9153709471ad18f56122`.

## Checked statements

* **M, local.** `cut_product_bound` in `FortyEightProducts` proves the
  integer positive-part inequality B'ₘ ≥ (Bₘ − Bₘ₋₁ Σ h'ᵢ)₊ for m≥1.
  It uses one common evaluation variable, not a formal tensor product
  of the forms. `Joint` means that every sublist of size at most a of
  the **original** forms is independent over the infinite field. The
  forms lie in the indexed parent planes. The cuts can be arbitrary and
  correlated, and h'ᵢ is the actual dimension drop in the parent plane.
  The proof selects pivots in the quotient by each cut, simultaneously
  avoids the selected hyperplanes on the annihilator of each prefix list,
  proves independence by maximal-weight evaluation, and counts missing
  words by deletion of one position. There is no assumption that the
  surviving forms are in general position.
* **M, reduction to actual endpoint spans.** At a strict long input
  (c ≥ L+5) with E>3b, `true_top` proves c ≤ d = ⌊rL/E⌋ < r ≤ Upper,
  d strict and rank unchanged. `from_endpoint` projects an actual span
  there to the integer grid at c; it checks the matching route **at d**.
  No monotonicity of any geometric gate is assumed. Unmatched endpoints
  satisfy σ < E, a≥7, 3(L+d)<aL, s=⌊E/L⌋=⌊r/d⌋, 1≤s,
  2s+1≤a and 0<Y=E mod L<δ=r mod d<d. If a≤64, b<400a then
  b≤25599, d≤521773 and s≤31. This last assertion is a proved bound,
  not a finite exhaustion.
* **M, conditional integration.** `paper_of_teams` supplies the original
  thirteen `RectangularH3.PaperInputs` fields given the two common gates,
  the endpoint team witnesses and an actual witness outside the selected
  endpoint filter. The 4–12 team needs only 7–12 on this thick arm.
  The 48+ input still requires a genuine span argument at those endpoints.
  The already proved independent boundary theorem is
  `RectangularH3.Boundary.boundary_grid`; no equality case is substituted
  into the strict official target.

## Open

This is not a proof of `largeFirst`. The §3 local statement alone
does not supply the uncut generic owner lists for the H3 incidence,
the uniform evaluation/incidence bound, moving cuts and code iteration,
or the accompanying interval and geometry branches. Neither of the
paper interfaces is asserted to have an unconditional inhabitant.

## Replay

Lean 4.33.1, mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
Compile in the indicated order with the previous named modules on the
Lean path and `-j1 -DwarningAsError=true`. Build the pinned mathlib module
`Mathlib.Algebra.Module.Submodule.Union` if it is absent from a partial
cache. Mathlib-only arm: Counts, CutBasis, Evaluate, Products. H3 arm:
Budget (imports MatchingMultiples and BoundaryPlateau), Endpoints,
Teams. Prefix each basename with `FortyEight`. Both arms were checked
with Lean memory threshold 3000 MiB. The accompanying success logs are
Lean elaboration and named axiom audits, not independent kernel replay.

The final `FortyEightCurrent` imports `Wave15AxisRoutes` and Teams.
`exact_iff_current_teams` retains its short/near obligations, restricts
its old long arm to E≤3b for the common worker, and treats E>3b by
endpoint teams after matching, sliced zero, spare credit and axis gates.
`paper_of_current_teams` constructs the thirteen inputs conditionally
from those obligations. This final import graph exceeded the 3000 MiB
Lean threshold at interpreter startup; only this last file was rerun,
successfully with 3800 MiB. The two boundary declarations were re-audited
there without altering their proofs.
