import OfficialAfterCase3aLowInteger0925

namespace RectangularH3.Backwards107

theorem case3a_low_13_38_383_live_after_literal_a17_second_0925 :
    let Q : Scope := fun a b c =>
      a = 17 ∧ (b = 36 ∨ b = 37 ∨ b = 38) ∧ c = a+b+1
    let P := afterHit scopeAfterThirdWingA17First0925 Q
    P 13 38 383 ∧ Cap P 13 38 383 ∧ sharedSpineCase3aLowIntegerHit0925 13 38 383 := by
  obtain ⟨hp, hc, hh⟩ := case3a_low_integer_13_38_383_live_0925
  dsimp only
  refine ⟨⟨hp, hc, ?_⟩, ?_, hh⟩
  · intro ht
    exact (by decide : (13 : ℕ) ≠ 17) ht.1
  · intro hu hpn
    exact hc hu hpn.1

#print axioms case3a_low_13_38_383_live_after_literal_a17_second_0925

end RectangularH3.Backwards107
