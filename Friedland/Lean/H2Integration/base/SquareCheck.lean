import SquareNew
open scoped Nat BigOperators
namespace SquareOfficial
def H2 : Prop :=
  ∀ a m : ℕ, 3 ≤ a → a ≤ m → m < (a-1)*(m-1) →
    (∀ p : ℕ, (a,m,m) ≠ (3,2*p+1,2*p+1)) →
    a ≠ 5 → a ≠ 6 → a ≠ 7 →
    let r := a*m*m ⌈/⌉ (a+m+m-2)
    let D := 2*(a*m*m)+1
    ∃ x : Fin r → Fin a → Fin D,
    ∃ y : Fin r → Fin m → Fin D,
    ∃ z : Fin r → Fin m → Fin D,
      ∀ T : Fin a → Fin m → Fin m → ℂ,
        ∃ u : Fin r → Fin a → ℂ,
        ∃ v : Fin r → Fin m → ℂ,
        ∃ w : Fin r → Fin m → ℂ,
          ∀ i j k,
            T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
              ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
              ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))
theorem exact_statement : H2 = ResearchVerification.Friedland.H2AnchorEquivalence.H2Exact := rfl
#print axioms exact_statement
end SquareOfficial

#print axioms ResearchVerification.Friedland.SquareH2.CompleteCoverage.finite_anchor
#print axioms ResearchVerification.Friedland.SquareH2.CompleteCoverage.exact_of_inputs
#print axioms ResearchVerification.Friedland.SquareH2.ProjectedCases.literal_inputs
#print axioms ResearchVerification.Friedland.SquareH2.ProjectedCases.exact_of_projected
#check ResearchVerification.Friedland.SquareH2.ProjectedCases.exact_of_projected
