import OfficialAfterThirdWingA17FifthD9Transferred1031

namespace RectangularH3.Backwards107

/-- Read the actual latest scope on the original THIRD BAND strip. The
scope already requires Cap full via the first cut. Once Cap full holds,
all subsequent Cap conditions hold without further tests. -/
theorem band_scope_on_archived_strip_1104 {a b c : ℕ}
    (ha : 13 ≤ a) (hb : b ≤ 64) (hc : L a b+5 ≤ c)
    (hE : 2*b < deficit a b c) :
    scopeAfterThirdWingA17FifthD91031 a b c ↔
      Cap full a b c ∧ ¬ centeredSevenPairedHit0115 a b c ∧
      ¬ allPencilSpareHit0243 a b c ∧ ¬ allBoundaryMatchingHit0702 a b c := by
  have h3 : c ≠ a+b+1 := by unfold L at hc; omega
  have h4 : ¬ c ≤ L a b+4 := by omega
  have h6 : a ≠ 6 := by omega
  have hhalf : ¬ 2*deficit a b c ≤ 3*b := by omega
  have h9 : ¬ case3aD9FixedRankHit1031 a b c := by
    rintro ⟨rfl,rfl,_,hr⟩
    unfold deficit at hE
    rw [hr] at hE
    omega
  have hg9 : ¬ thirdG9PureHitNext a b c := by
    rintro (h | h)
    · have h' := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) h
      simp at h'
      omega
    · have h' := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) h
      simp at h'
      omega
  have hb9 : ¬ thirdArchiveBinaryHitNext a b c := by
    intro h
    have h' := congrArg (fun p : ℕ × ℕ × ℕ => p.1) h
    simp at h'
    omega
  simp [scopeAfterThirdWingA17FifthD91031, scopeAfterCase3aD9A17Fourth1031,
    scopeAfterThirdWingA17Fourth1015, scopeAfterCase3aTwoOddA17Third1000,
    scopeAfterThirdWingA17Third0959, scopeAfterCase3aTwoAndHighInteger0941,
    scopeAfterCase3aTwoInteger0941, scopeAfterCase3aLowIntegerCombined0925,
    scopeBeforeCase3aLowIntegerCombined0925, scopeAfterThirdWingA17First0925,
    scopeBeforeCase3a0848, scopeAfterWingA16Fourth0828,
    scopeAfterWingA16Third0808, scopeAfterWingA16Second0749, scopeAfterWingA16First0734,
    scopeAfterAllPencilSpare0702, afterHit, full, finiteNegative387HitNext,
    thirdMatchingResidueHitNext, thirdPencilHitNext, thirdSpareOwnerHitNext,
    sixOneActualHit, hg9, hb9, thirdWideNonFourHitNext, thirdDirectFourHitNext,
    thirdAllFourHitNext, thirdArchiveOutsideHitNext, archiveWingConstructiveHitNext,
    thirdWingG9PureHit2305, thirdWingThinA14FirstHit2329, thirdWingThinA14SecondHit2348,
    thirdWingThinA15FirstHit0004, thirdWingThinA15SecondHit0004, thirdWingThinA15ThirdHit0024,
    bandCheapHit0158, allPencilSpareHit0243, thirdWingA16FirstHit0718,
    thirdWingA16SecondHit0734, thirdWingA16ThirdHit0749, thirdWingA16FourthHit0808,
    thirdWingA16FifthHit0828, thirdWingA17FirstHit0910, thirdWingA17SecondHit0925,
    sharedSpineCase3aLowIntegerHit0925, sharedSpineCase3aTwoIntegerHit0941,
    sharedSpineCase3aHighIntegerHit0941, sharedSpineCase3aHighHit0848,
    thirdWingA17ThirdHit0959, sharedSpineCase3aTwoOddResidualHit1000,
    thirdWingA17FourthHit1015, h9, thirdWingA17FifthD9Hit1031, h3, h4, h6, hhalf]
  constructor
  · intro h
    tauto
  · intro h
    have hcap : Cap full a b c := h.1
    have allCaps {P : Scope} : Cap P a b c := fun hu _ => hcap hu trivial
    repeat' (first | exact allCaps | constructor | tauto)

#print axioms band_scope_on_archived_strip_1104
end RectangularH3.Backwards107
