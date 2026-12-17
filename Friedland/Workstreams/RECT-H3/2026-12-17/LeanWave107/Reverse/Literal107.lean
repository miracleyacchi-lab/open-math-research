import MiddleAndRoutes107

/-! Verbatim definitions from the staged OMA reductions, in a private
research namespace. This is not an upstream filing or checker result.
The parent and the open child are deliberately kept distinct. -/
namespace RectangularH3.Backwards107.Reference
open scoped Nat BigOperators

def H3 : Prop := ∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
    let r := a*b*c ⌈/⌉ (a+b+c-2)
    let D := 2*(a*b*c)+1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))

def H2 : Prop :=
  ∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a - 1) * (b - 1) →
    (a, c) ≠ (4, b + 1) →
    (a, c) ≠ (5, b + 1) →
    (∀ k : ℕ, (a, b, c) ≠ (4, 2 * k, 2 * k + 2)) →
    (∀ k : ℕ, (a, b, c) ≠ (6, 2 * k, 2 * k + 4)) →
    let r := a * b * c ⌈/⌉ (a + b + c - 2)
    let D := 2 * (a * b * c) + 1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

theorem strict_literal : H3 = H3Exact := rfl

theorem child_literal : H2 ↔ All child := by
  constructor
  · rintro h a b c hs ⟨h4,h5,h42,h64⟩
    exact h a b c hs.first hs.ordered₁ hs.ordered₂ hs.upper h4 h5 h42 h64
  · intro h a b c ha hab hbc hu h4 h5 h42 h64
    exact h a b c ⟨ha,hab,hbc,hu⟩ ⟨h4,h5,h42,h64⟩

theorem strict_iff_open (m : Middle) : H3 ↔ OpenCells full :=
  official_iff_cells m

theorem child_iff_open (m : Middle) : H2 ↔ OpenCells child :=
  child_literal.trans (child_iff_cells m)

#print axioms strict_literal
#print axioms child_literal
#print axioms strict_iff_open
#print axioms child_iff_open
end RectangularH3.Backwards107.Reference
