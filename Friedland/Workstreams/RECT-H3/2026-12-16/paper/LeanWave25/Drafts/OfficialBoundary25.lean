import AllSmallSeven24
import Target

open scoped BigOperators Nat

namespace RectangularH3.OfficialBoundary25
/-- Upstream declaration body from reductions/...R1.lean at
4850633d8d3fca5dde3992ce0c7e7e3c9687bbbb, isolated here rather than
claiming that this is a checker submission. -/
def H3 : Prop := ∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
    let r := a*b*c ⌈/⌉ (a+b+c-2)
    let D := 2*(a*b*c)+1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))

theorem exact_target_matches : H3 ↔ H3Exact := Iff.rfl

/-- The already checked short branch in the literal upstream quantifier order,
without rewriting the opening grid or moving the target tensor quantifier. -/
theorem short_four_to_seven_literal (a b c : ℕ)
    (ha : 4 ≤ a) (hab : a ≤ b) (hbc : b < c) (hc : c < (a-1)*(b-1))
    (h7 : a ≤ 7) (hshort : c ≤ L a b) :
    let r := a*b*c ⌈/⌉ (a+b+c-2)
    let D := 2*(a*b*c)+1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k)) :=
  SubmissionWave24.all_short_four_to_seven ⟨ha,hab,hbc,hc⟩ h7 hshort

#print axioms exact_target_matches
#print axioms short_four_to_seven_literal
end RectangularH3.OfficialBoundary25
