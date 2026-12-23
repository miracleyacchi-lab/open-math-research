import P42ExactCutList1015
namespace RectangularH3.Backwards107

theorem p42_early_ancestors1015 {a b c : ℕ}
    (hp : scopeAfterFourFirstExcessShort1015 a b c) :
    scopeAfterFive8120853 a b c ∧
    scopeAfterEvenSmallShort0058 a b c ∧
    scopeAfterLowerOddBoundary0225 a b c ∧
    scopeAfterOddSevenT42333 a b c ∧
    scopeAfterPureNumericRoster1858 a b c ∧
    scopeAfterActiveShift0338 a b c := by
  have hp39 : scopeAfterFive8120853 a b c := hp.1.1.1
  have hp37 : scopeAfterFive10140812 a b c := hp39.1.1
  have hp36 : scopeAfterSeven77170711 a b c := hp37.1
  have hp26 : scopeAfterLowerOddBoundary0225 a b c :=
    hp36.1.1.1.1.1.1.1.1.1.1
  have hp24 : scopeAfterEvenSmallShort0058 a b c := hp26.1.1
  have hp22 : scopeAfterOddSevenT42333 a b c := hp24.1.1
  have hp3 : scopeAfterPureNumericRoster1858 a b c :=
    hp26.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hp29 : scopeAfterActiveShift0338 a b c := hp37.1.1.1.1.1.1.1.1
  exact ⟨hp39,hp24,hp26,hp22,hp3,hp29⟩

#print axioms p42_early_ancestors1015
end RectangularH3.Backwards107
