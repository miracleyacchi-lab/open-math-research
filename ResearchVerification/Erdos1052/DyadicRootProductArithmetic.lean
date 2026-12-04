import Mathlib

namespace ResearchVerification.Erdos1052

/-- Second-order product expansion, without any positivity assumption. -/
theorem dyadicRootProduct_expansion (m : ℤ) (xs : List ℤ) :
    ∃ s t : ℤ,
      (xs.map (fun x => 1 + m * x)).prod = 1 + m * s ∧
      (xs.map (fun x => 1 + 2 * m * x)).prod = 1 + 2 * m * s + 2 * m^2 * t := by
  induction xs with
  | nil => exact ⟨0, 0, by simp, by simp⟩
  | cons v xs ih =>
      obtain ⟨s, t, hs, ht⟩ := ih
      refine ⟨v + s + m*v*s, t + v*s + 2*m*v*t, ?_, ?_⟩
      · simp only [List.map_cons, List.prod_cons]
        rw [hs]
        ring
      · simp only [List.map_cons, List.prod_cons]
        rw [ht]
        ring

/-- The linear terms in a complete root product cancel to second order. -/
theorem dyadicRootProduct_congruence (m : ℤ) (xs : List ℤ) :
    2*m^2 ∣ (xs.map (fun x => 1 + 2*m*x)).prod - 1 -
      2*((xs.map (fun x => 1 + m*x)).prod - 1) := by
  obtain ⟨s, t, hs, ht⟩ := dyadicRootProduct_expansion m xs
  refine ⟨t, ?_⟩
  rw [hs, ht]
  ring

/-- Arithmetic endpoint of the pure star and multiplier-two ancestor bound. -/
theorem pureBroom_leafHeight (k r j v : ℕ)
    (hroot : k+2 ≤ j+v) (hreturn : j+1 < r) (hval : v ≤ r+1) :
    k+3 ≤ 2*r := by
  omega

#print axioms dyadicRootProduct_expansion
#print axioms dyadicRootProduct_congruence
#print axioms pureBroom_leafHeight

end ResearchVerification.Erdos1052
