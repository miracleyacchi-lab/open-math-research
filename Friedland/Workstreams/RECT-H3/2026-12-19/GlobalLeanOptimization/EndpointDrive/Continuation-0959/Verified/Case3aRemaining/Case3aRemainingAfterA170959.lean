import Case3aRemainingExamples0959
import OfficialAfterThirdWingA17Third0959

namespace RectangularH3.Backwards107

private theorem preserve_low_endpoint {a b c : ℕ}
    (ha : a ≠ 17)
    (h : scopeAfterCase3aTwoAndHighInteger0941 a b c ∧
      Cap scopeAfterCase3aTwoAndHighInteger0941 a b c) :
    scopeAfterThirdWingA17Third0959 a b c ∧ Cap scopeAfterThirdWingA17Third0959 a b c :=
  ⟨⟨h.1,h.2,fun hh => ha hh.1⟩,fun hu hs => h.2 hu hs.1⟩

theorem case3a_f789_live_after_a17_third_0959 :
    (scopeAfterThirdWingA17Third0959 13 36 360 ∧ Cap scopeAfterThirdWingA17Third0959 13 36 360) ∧
    (scopeAfterThirdWingA17Third0959 13 38 375 ∧ Cap scopeAfterThirdWingA17Third0959 13 38 375) ∧
    (scopeAfterThirdWingA17Third0959 13 40 391 ∧ Cap scopeAfterThirdWingA17Third0959 13 40 391) :=
  ⟨preserve_low_endpoint (by decide) case3a_current_f7_live_0959,
   preserve_low_endpoint (by decide) case3a_current_f8_live_0959,
   preserve_low_endpoint (by decide) case3a_current_f9_live_0959⟩

#print axioms case3a_f789_live_after_a17_third_0959
end RectangularH3.Backwards107
