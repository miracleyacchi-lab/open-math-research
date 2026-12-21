import OfficialAdaptiveRemainder2258

namespace RectangularH3.AxisGraph
open Nodal

/-- Direct two-normal construction with its actual q threshold. The older
first-axis bound 13 was only a way to ensure floor(L/2)≥4. -/
theorem strict_two_grid_width_2320 {a b c : ℕ} (hs : Strict a b c) (hwidth : 8 ≤ L a b)
    (hE : deficit a b c = L a b+2)
    (hslack : (expected a b c-c)*(L a b%2) ≤
      expected a b c*L a b-deficit a b c*c) :
    GridSpan a b c (expected a b c) := by
  have hb := hs.ordered₁
  have hd : 0 < (2:ℕ) := by decide
  rw [hE] at hslack
  obtain ⟨hc,hbgt⟩ := budget hs hd hE
  have hL₂ : 2*2 ≤ L a b := by omega
  obtain ⟨q, _, hLq, hcost⟩ := (integral_iff hd hc hbgt).mpr ⟨hL₂,hslack⟩
  let Q := L a b/2
  have hqle : q ≤ Q := (Nat.le_div_iff_mul_le hd).mpr (by rwa [Nat.mul_comm])
  have hQ : 4 ≤ Q := by dsimp only [Q]; omega
  have hLQ : 2*Q ≤ L a b := Nat.mul_div_le _ _
  have hcost' := hcost.trans (Nat.mul_le_mul_left _ hqle)
  have hR : a*b = expected a b c + (L a b+2) := by unfold deficit at hE; omega
  apply grid_of_complex
  apply Packing.span_of_direct (Nat.add_sub_of_le hc) hcost'
  intro T _ hT mark
  exact marked_direct_two hs.first hb hR hQ hLQ hT mark

#print axioms strict_two_grid_width_2320
end RectangularH3.AxisGraph

namespace RectangularH3.Backwards107

def smallSecondActualHit2320 (a b c : ℕ) : Prop :=
  8 ≤ L a b ∧ deficit a b c = L a b+2 ∧
  (expected a b c-c)*(L a b%2) ≤ expected a b c*L a b-deficit a b c*c

theorem valid_small_second_actual_2320 : Valid smallSecondActualHit2320 := by
  rintro a b c hs ⟨hw,hE,hslack⟩
  exact AxisGraph.strict_two_grid_width_2320 hs hw hE hslack

abbrev scopeAfterSmallSecond2320 :=
  afterHit scopeAfterAdaptiveRemainder2258 smallSecondActualHit2320

theorem official_after_small_second_2320 :
    H3Exact ↔ Ends scopeAfterSmallSecond2320 :=
  official_after_adaptive_remainder_2258.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_small_second_actual_2320)).trans all_iff_ends)

#print axioms valid_small_second_actual_2320
#print axioms official_after_small_second_2320
end RectangularH3.Backwards107
