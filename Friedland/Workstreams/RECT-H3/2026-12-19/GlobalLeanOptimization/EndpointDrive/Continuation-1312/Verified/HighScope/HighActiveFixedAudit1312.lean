import Case3aScope0848

namespace RectangularH3.Backwards107

/-- Three active concrete certificate targets are outside the proposed high
cut, independently of when the official combined consumer can be sealed. -/
theorem fixed_certificate_targets_outside_high1312 :
    (¬ sharedSpineCase3aHighHit0848 25 47 75) ∧
    (¬ sharedSpineCase3aHighHit0848 13 38 375) ∧
    (¬ sharedSpineCase3aHighHit0848 13 13 95) := by
  unfold sharedSpineCase3aHighHit0848
  decide +kernel

/-- This is only disjointness from the high cut, not an assertion of current
Scope membership or a new official exclusion. -/
theorem rank437_d8_outside_high1312 {c : ℕ}
    (h : expected 13 38 c = 437) : ¬ sharedSpineCase3aHighHit0848 13 38 c := by
  have hE : deficit 13 38 c = 57 := by simp [deficit, h]
  intro hc
  exact (by decide : ¬ L 13 38 + 10 ≤ 57) (hE ▸ hc.2.1)

#print axioms fixed_certificate_targets_outside_high1312
#print axioms rank437_d8_outside_high1312
end RectangularH3.Backwards107
