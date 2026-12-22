import Seven7717CutP350711

namespace RectangularH3.Backwards107

/-- Projection from the exact named cumulative P36 scope to the scopes at
which the early width proofs were originally accepted. No new hit list. -/
theorem p36_early_ancestor_facts0812 {a b c : ℕ}
    (hp : scopeAfterSeven77170711 a b c) :
    scopeAfterOddSevenT42333 a b c ∧
    scopeAfterEvenSmallShort0058 a b c ∧
    scopeAfterLowerOddBoundary0225 a b c ∧
    scopeAfterPureNumericRoster1858 a b c := by
  have hp26 : scopeAfterLowerOddBoundary0225 a b c :=
    hp.1.1.1.1.1.1.1.1.1.1
  have hp24 : scopeAfterEvenSmallShort0058 a b c := hp26.1.1
  have hp22 : scopeAfterOddSevenT42333 a b c := hp24.1.1
  have hp3 : scopeAfterPureNumericRoster1858 a b c :=
    hp26.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  exact ⟨hp22,hp24,hp26,hp3⟩

#print axioms p36_early_ancestor_facts0812
end RectangularH3.Backwards107
