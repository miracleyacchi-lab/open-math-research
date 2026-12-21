import Case3aLowLive0848
import OfficialAfterCase3aTwoAndHighInteger0941

namespace RectangularH3.Backwards107

private theorem lift_live {P H : Scope} {a b c : ℕ}
    (h : P a b c ∧ Cap P a b c) (hn : ¬ H a b c) :
    afterHit P H a b c ∧ Cap (afterHit P H) a b c :=
  ⟨⟨h.1,h.2,hn⟩, fun hu hx => h.2 hu hx.1⟩

private theorem latest_integer_scope_live {a b c : ℕ}
    (h : scopeBeforeCase3a0848 a b c ∧ Cap scopeBeforeCase3a0848 a b c)
    (h1 : ¬ thirdWingA17FirstHit0910 a b c)
    (h2 : ¬ thirdWingA17SecondHit0925 a b c)
    (h3 : ¬ sharedSpineCase3aLowIntegerHit0925 a b c)
    (h4 : ¬ sharedSpineCase3aTwoIntegerHit0941 a b c)
    (h5 : ¬ sharedSpineCase3aHighIntegerHit0941 a b c) :
    scopeAfterCase3aTwoAndHighInteger0941 a b c ∧
      Cap scopeAfterCase3aTwoAndHighInteger0941 a b c :=
  lift_live (lift_live (lift_live (lift_live (lift_live h h1) h2) h3) h4) h5

theorem case3a_current_f7_live_0959 :
    scopeAfterCase3aTwoAndHighInteger0941 13 36 360 ∧
      Cap scopeAfterCase3aTwoAndHighInteger0941 13 36 360 := by
  obtain ⟨hp,hcap,_,_⟩ := case3a_low_7_live_0848
  apply latest_integer_scope_live ⟨hp,hcap⟩
  · unfold thirdWingA17FirstHit0910; decide +kernel
  · unfold thirdWingA17SecondHit0925; decide +kernel
  · unfold sharedSpineCase3aLowIntegerHit0925; decide +kernel
  · unfold sharedSpineCase3aTwoIntegerHit0941; decide +kernel
  · unfold sharedSpineCase3aHighIntegerHit0941 sharedSpineCase3aHighHit0848; decide +kernel

#print axioms case3a_current_f7_live_0959

theorem case3a_current_f8_live_0959 :
    scopeAfterCase3aTwoAndHighInteger0941 13 38 375 ∧
      Cap scopeAfterCase3aTwoAndHighInteger0941 13 38 375 := by
  obtain ⟨hp,hcap,_,_⟩ := case3a_low_8_live_0848
  apply latest_integer_scope_live ⟨hp,hcap⟩
  · unfold thirdWingA17FirstHit0910; decide +kernel
  · unfold thirdWingA17SecondHit0925; decide +kernel
  · unfold sharedSpineCase3aLowIntegerHit0925; decide +kernel
  · unfold sharedSpineCase3aTwoIntegerHit0941; decide +kernel
  · unfold sharedSpineCase3aHighIntegerHit0941 sharedSpineCase3aHighHit0848; decide +kernel

#print axioms case3a_current_f8_live_0959

theorem case3a_current_f9_live_0959 :
    scopeAfterCase3aTwoAndHighInteger0941 13 40 391 ∧
      Cap scopeAfterCase3aTwoAndHighInteger0941 13 40 391 := by
  obtain ⟨hp,hcap,_,_⟩ := case3a_low_9_live_0848
  apply latest_integer_scope_live ⟨hp,hcap⟩
  · unfold thirdWingA17FirstHit0910; decide +kernel
  · unfold thirdWingA17SecondHit0925; decide +kernel
  · unfold sharedSpineCase3aLowIntegerHit0925; decide +kernel
  · unfold sharedSpineCase3aTwoIntegerHit0941; decide +kernel
  · unfold sharedSpineCase3aHighIntegerHit0941 sharedSpineCase3aHighHit0848; decide +kernel

#print axioms case3a_current_f9_live_0959

end RectangularH3.Backwards107
