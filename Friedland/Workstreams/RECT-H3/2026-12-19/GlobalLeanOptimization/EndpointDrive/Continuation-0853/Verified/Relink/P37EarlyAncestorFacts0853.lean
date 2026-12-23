import Five1014CutP360812

namespace RectangularH3.Backwards107

/-- Projection from the exact named cumulative P37 scope to the scopes at
which the early width proofs were originally accepted. No new hit list. -/
theorem p37_early_ancestor_facts0853 {a b c : ℕ}
    (hp : scopeAfterFive10140812 a b c) :
    scopeAfterOddSevenT42333 a b c ∧
    scopeAfterEvenSmallShort0058 a b c ∧
    scopeAfterLowerOddBoundary0225 a b c ∧
    scopeAfterPureNumericRoster1858 a b c := by
  have hp36 : scopeAfterSeven77170711 a b c := hp.1
  have hp26 : scopeAfterLowerOddBoundary0225 a b c :=
    hp36.1.1.1.1.1.1.1.1.1.1
  have hp24 : scopeAfterEvenSmallShort0058 a b c := hp26.1.1
  have hp22 : scopeAfterOddSevenT42333 a b c := hp24.1.1
  have hp3 : scopeAfterPureNumericRoster1858 a b c :=
    hp26.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  exact ⟨hp22,hp24,hp26,hp3⟩

#print axioms p37_early_ancestor_facts0853
end RectangularH3.Backwards107
