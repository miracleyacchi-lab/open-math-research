import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.Complex.Basic

open scoped Nat BigOperators
namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R1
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
end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R1

open scoped Nat BigOperators

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a - 1) * (b - 1) →
    (a ≤ 12) →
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

def H2 : Prop :=
  ∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a - 1) * (b - 1) →
    (13 ≤ a ∧ a ≤ 24) →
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

def H3 : Prop :=
  ∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a - 1) * (b - 1) →
    (25 ≤ a ∧ a ≤ 47) →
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

def H4 : Prop :=
  ∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a - 1) * (b - 1) →
    (48 ≤ a) →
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 a b c ha hab hbc hc h₁ h₂ h₃ h₄
  by_cases h12 : a ≤ 12
  · exact h1 a b c ha hab hbc hc h12 h₁ h₂ h₃ h₄
  by_cases h24 : a ≤ 24
  · exact h2 a b c ha hab hbc hc ⟨by omega, h24⟩ h₁ h₂ h₃ h₄
  by_cases h47 : a ≤ 47
  · exact h3 a b c ha hab hbc hc ⟨by omega, h47⟩ h₁ h₂ h₃ h₄
  · exact h4 a b c ha hab hbc hc (by omega) h₁ h₂ h₃ h₄

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R1_H2_R1

#print axioms OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R1_H2_R1.main
