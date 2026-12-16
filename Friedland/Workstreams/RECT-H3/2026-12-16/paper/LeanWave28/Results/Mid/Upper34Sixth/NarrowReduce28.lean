import NarrowResult28
import NarrowSlots28

/-! All obligations are genuine tangent-space conclusions, with no
particular artifact, auxiliary space, or search predicate required. -/
namespace RectangularH3.SplitBatch27.Narrow
open Packet
set_option maxHeartbeats 24000000
set_option maxRecDepth 16384

def Three28 : Prop := SpanAt 19 19 188 ∧ SpanAt 21 21 231 ∧ SpanAt 21 21 235

theorem three_of_smallUpper34 (p : SmallUpper34Goal) : Three28 := by
  refine ⟨p ?_ ?_ ?_ ?_ ?_ ?_, p ?_ ?_ ?_ ?_ ?_ ?_, p ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    first | decide | (constructor <;> decide)

theorem residual_of_three (h3 : Three28) : Residual28 := by
  intro a ha ha' b c _ hb _ _ hz
  have e₁ : (a+32*b+4096*c)%32=a := by omega
  have e₂ : (a+32*b+4096*c)/32%128=b := by omega
  have e₃ : (a+32*b+4096*c)/4096=c := by omega
  rcases ready_slots ha ha' hz with hr | ht
  · have hg := grid_of_routed hr
    rw [e₁,e₂,e₃] at hg
    exact complex_of_grid hg
  conv =>
    arg 1; rw [← e₁]
  conv =>
    arg 2; rw [← e₂]
  conv =>
    arg 3; rw [← e₃]
  rcases ht with ht | ht | ht
  · rw [ht]
    exact h3.1
  · rw [ht]
    exact h3.2.1
  rw [ht]
  exact h3.2.2

theorem smallUpper34_iff_three :
    (∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → b ≤ 34 →
      2 * L a b ≤ c + 5 → 3 * b < deficit a b c → SpanAt a b c) ↔ Three28 :=
  ⟨three_of_smallUpper34, fun h => smallUpper34_iff_residual28.mpr (residual_of_three h)⟩

#print axioms three_of_smallUpper34
#print axioms residual_of_three
#print axioms smallUpper34_iff_three
end RectangularH3.SplitBatch27.Narrow
