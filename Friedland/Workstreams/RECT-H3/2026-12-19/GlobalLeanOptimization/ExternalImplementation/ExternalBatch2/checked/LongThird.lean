import LowDeficitProjection127

/-!
# LowDeficit LongThird band: 2 * b < e ≤ 3 * b

Discharges the exact endpoint specification (`live_iff`), the excess lower
bound `3 ≤ e - L a b` (matching `ROW3.md §3`), and the downward projection
hookup to `GridSpan a b c (expected a b c)` from any actual witness
`d ∈ [c, liveHi a b e]`.
-/

namespace RectangularH3.LowDeficit127.LongThird

open scoped Nat

/-- In `LongThird`, `f = e - L a b` is always at least `3` (as stated in `ROW3.md §3`). -/
theorem excess_ge_three {a b e : Nat} (hab : a ≤ b) (hL : 2 ≤ a + b) (he_lo : 2 * b < e) :
    3 ≤ e - L a b := by
  unfold L
  omega

/-- Exact endpoint specification extracted from `live_iff` for any `e` in `LongThird`. -/
theorem endpoint_spec {a b e : Nat}
    (ha : 13 ≤ a) (hab : a ≤ b)
    (he_lo : 2 * b < e) (_he_hi : e ≤ 3 * b)
    (hR : 0 < a * b - e) (hlive : liveLo a b e ≤ liveHi a b e) :
    let d := liveHi a b e
    Strict a b d ∧ L a b + 5 ≤ d ∧ deficit a b d = e ∧
      expected a b d = a * b - e ∧ 3 ≤ e - L a b := by
  have he_pos : 0 < e := by omega
  obtain ⟨hs, hgap, hdef⟩ := (live_iff ha hab he_pos hR).mpr ⟨hlive, le_rfl⟩
  have hr : expected a b (liveHi a b e) = a * b - e := by
    unfold deficit at hdef
    omega
  exact ⟨hs, hgap, hdef, hr, excess_ge_three hab (by omega) he_lo⟩

/-- Downward transport on the same critical plateau from any actual witness
`d ∈ [c, liveHi a b e]` in `LongThird` (e.g. `d = x`, the last point before
the reduced-denominator tail). -/
theorem grid_of_witness {a b c d e : Nat}
    (ha : 13 ≤ a) (hab : a ≤ b)
    (he_lo : 2 * b < e) (_he_hi : e ≤ 3 * b)
    (hR : 0 < a * b - e)
    (hc_lo : liveLo a b e ≤ c) (hcd : c ≤ d) (hd_hi : d ≤ liveHi a b e)
    (hw : GridSpan a b d (a * b - e)) :
    GridSpan a b c (expected a b c) :=
  concrete_grid_from_live_point ha hab (by omega) hR hc_lo hcd hd_hi hw

#print axioms excess_ge_three
#print axioms endpoint_spec
#print axioms grid_of_witness

end RectangularH3.LowDeficit127.LongThird
