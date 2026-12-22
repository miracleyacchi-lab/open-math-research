import ThirdFiniteAllocationGridResidualRelink1300

namespace RectangularH3.EarlyTransport46
open RectangularH3.ThirdGapRecovered

set_option maxRecDepth 30000 in
set_option maxHeartbeats 22000000 in
theorem historical_negative_the_four_wing_keys_next :
    historicalNegative.filter (fun q => wingScope q.1 q.2) =
      [(13,27),(14,49),(15,31),(18,37)] := by rfl

theorem historical_negative_wing_grid_of_four_next
    (h₁ : GridSpan 13 27 41 (expected 13 27 41))
    (h₂ : GridSpan 14 49 64 (expected 14 49 64))
    (h₃ : GridSpan 15 31 47 (expected 15 31 47))
    (h₄ : GridSpan 18 37 56 (expected 18 37 56))
    {a b : ℕ} (hc : (a,b) ∈ historicalNegative) (hw : wingScope a b = true) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  have hm : (a,b) ∈ historicalNegative.filter (fun q => wingScope q.1 q.2) :=
    List.mem_filter.mpr ⟨hc,hw⟩
  rw [historical_negative_the_four_wing_keys_next] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h|h|h|h
  · cases h
    exact h₁
  · cases h
    exact h₂
  · cases h
    exact h₃
  · cases h
    exact h₄

theorem historical_negative_387_of_old_and_four_next
    (old : ∀ {a b : ℕ}, (a,b) ∈ historicalNegative → hit actualMasks a b = true →
      GridSpan a b (a+b+1) (expected a b (a+b+1)))
    (h₁ : GridSpan 13 27 41 (expected 13 27 41))
    (h₂ : GridSpan 14 49 64 (expected 14 49 64))
    (h₃ : GridSpan 15 31 47 (expected 15 31 47))
    (h₄ : GridSpan 18 37 56 (expected 18 37 56))
    {a b : ℕ} (hc : (a,b) ∈ historicalNegative) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  have hx := List.all_eq_true.mp historical_negative_partition _ hc
  cases hA : hit actualMasks a b
  · cases hR : hit remainingMasks a b
    · cases hW : wingScope a b
      · simp [exactGate,hA,hR,hW] at hx
      · exact historical_negative_wing_grid_of_four_next h₁ h₂ h₃ h₄ hc hW
    · exact thirdResidualArchive_grid_next hc hR
  · exact old hc hA

end RectangularH3.EarlyTransport46
