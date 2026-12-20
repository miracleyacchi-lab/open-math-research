import ThirdWingGate110
import ThirdThinRoute109
import ThirdThinFamily109

namespace RectangularH3.EarlyTransport46

def ThirdThinFamilyHitNext (a b : ℕ) : Prop :=
  ∃ k : ℕ, 6 ≤ k ∧ a = 5*k ∧ b = 20*k-2

def ThirdThinRemainNext (a b s : ℕ) : Prop :=
  ThirdThinBeyondMatching109 a b s ∧ ¬ WingAOPHit110 a b ∧
    ¬ ThirdThinFamilyHitNext a b

def ThirdNegativeRemainNext (a b s : ℕ) : Prop :=
  ThirdNegativeLeft109 a b s ∧ ¬ WingAOPHit110 a b ∧
    ¬ ThirdThinFamilyHitNext a b

/-- Sufficient residual scope for the standalone third-gap route;
the counters concern widths, not the whole EARLY field. -/
theorem third_gap_of_remaining_next {a b : ℕ} (ha : 4 ≤ a) (hab : a ≤ b)
    (thin : ∀ s, ThirdThinRemainNext a b s →
      GridSpan a b (a+b+1) (expected a b (a+b+1)))
    (neg : ∀ s, ThirdNegativeRemainNext a b s →
      GridSpan a b (a+b+1) (expected a b (a+b+1))) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  by_cases hw : WingAOPHit110 a b
  · exact wing_aop_grid110 hw
  by_cases hf : ThirdThinFamilyHitNext a b
  · rcases hf with ⟨k, hk, rfl, rfl⟩
    exact third_gap_thin_family_grid109 hk
  exact third_gap_after_thin_matching109 ha hab
    (fun s hs => thin s ⟨hs, hw, hf⟩)
    (fun s hs => neg s ⟨hs, hw, hf⟩)

#print axioms third_gap_of_remaining_next

end RectangularH3.EarlyTransport46
