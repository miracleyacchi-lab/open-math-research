import LowDeficitProjection127

/-!
# LowDeficit LongSecond band: L a b + 6 < e ≤ 2 * b

Discharges the exact arithmetic, endpoint-extraction (`live_iff`),
`WIDTHFREE_SECOND §5` slot inequalities `(S)` for `b ≥ 350, b ≥ 4 * a` (`k = 9`),
and downward projection hookups without introducing new conditional wrapper
structures, `sorry`, `admit`, additional axioms, or `native_decide`.
-/

namespace RectangularH3.LowDeficit127.LongSecond

open scoped Nat

/-- Exact endpoint specification extracted from `live_iff` for any `e` in `LongSecond`. -/
theorem endpoint_spec {a b e : Nat}
    (ha : 13 ≤ a) (hab : a ≤ b)
    (he_lo : L a b + 6 < e) (_he_hi : e ≤ 2 * b)
    (hR : 0 < a * b - e) (hlive : liveLo a b e ≤ liveHi a b e) :
    let d := liveHi a b e
    Strict a b d ∧ L a b + 5 ≤ d ∧ deficit a b d = e ∧
      expected a b d = a * b - e ∧ 7 ≤ e - L a b := by
  have he_pos : 0 < e := by omega
  obtain ⟨hs, hgap, hdef⟩ := (live_iff ha hab he_pos hR).mpr ⟨hlive, le_rfl⟩
  have hr : expected a b (liveHi a b e) = a * b - e := by
    unfold deficit at hdef
    omega
  exact ⟨hs, hgap, hdef, hr, by omega⟩

/-- In `LongSecond` with `a ≥ 13`, any live point satisfies `e < c`
(matching the lower bound used in `WIDTHFREE_SECOND §1`). -/
theorem deficit_lt_c {a b c e : Nat}
    (ha : 13 ≤ a) (hab : a ≤ b)
    (he_lo : L a b + 6 < e) (he_hi : e ≤ 2 * b)
    (hR : 0 < a * b - e)
    (hc_lo : liveLo a b e ≤ c) (hc_hi : c ≤ liveHi a b e) :
    e < c := by
  have he_pos : 0 < e := by omega
  obtain ⟨hs, _, hdef⟩ := (live_iff ha hab he_pos hR).mpr ⟨hc_lo, hc_hi⟩
  have hlong : 3 * L a b < c :=
    long_of_low_deficit hs ha (by rw [hdef]; omega)
  have hL : b ≤ L a b := by
    unfold L
    omega
  omega

/-- Exact verification of the `WIDTHFREE_SECOND §5` slot inequalities `(S)`
for `a ≥ 13`, `b ≥ 350`, `b ≥ 4 * a`, with `k = 9`, `p = 10`, `t = 18`. -/
theorem widthfree_second_slot_S_k9 {a b e : Nat}
    (ha : 13 ≤ a) (hb350 : 350 ≤ b) (_hb4a : 4 * a ≤ b)
    (h3b : 3 * b < 2 * e) (he_hi : e ≤ 2 * b) :
    let k := 9
    let p := k + 1
    let t := 2 * k
    let b0 := b - k
    let E' := e - t
    let T := b0 / 2
    b0 < E' ∧ E' ≤ 2 * b0 ∧ p < a ∧
      t ≤ p + k - 1 ∧ k ≤ T ∧ (a - p) * T ≥ (a - 1) * k - t := by
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  change (a - 1) * 9 - 18 ≤ (a - 10) * ((b - 9) / 2)
  have hT : 170 ≤ (b - 9) / 2 := by omega
  have h1 : (a - 10) * 170 ≤ (a - 10) * ((b - 9) / 2) :=
    Nat.mul_le_mul_left (a - 10) hT
  omega

/-- Downward transport on the same critical plateau from any actual witness
`d ∈ [c, liveHi a b e]` in `LongSecond`. -/
theorem grid_of_witness {a b c d e : Nat}
    (ha : 13 ≤ a) (hab : a ≤ b)
    (he_lo : L a b + 6 < e) (_he_hi : e ≤ 2 * b)
    (hR : 0 < a * b - e)
    (hc_lo : liveLo a b e ≤ c) (hcd : c ≤ d) (hd_hi : d ≤ liveHi a b e)
    (hw : GridSpan a b d (a * b - e)) :
    GridSpan a b c (expected a b c) :=
  concrete_grid_from_live_point ha hab (by omega) hR hc_lo hcd hd_hi hw

#print axioms endpoint_spec
#print axioms deficit_lt_c
#print axioms widthfree_second_slot_S_k9
#print axioms grid_of_witness

end RectangularH3.LowDeficit127.LongSecond
