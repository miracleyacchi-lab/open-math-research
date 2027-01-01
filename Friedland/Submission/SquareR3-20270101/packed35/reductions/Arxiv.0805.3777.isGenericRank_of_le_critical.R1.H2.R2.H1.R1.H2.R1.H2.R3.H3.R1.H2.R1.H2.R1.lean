import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1
import Mathlib

open scoped Nat BigOperators
namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ a m : ℕ, (a,m) ∈ ([(12,18), (13,15), (10,17), (11,15), (13,13), (10,12), (8,8)] : List (ℕ × ℕ)) →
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

def H2 : Prop :=
  ∀ a m : ℕ, (a,m) ∈ ([(13,17), (11,17), (11,16), (13,14), (12,13), (10,13)] : List (ℕ × ℕ)) →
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

def H3 : Prop :=
  ∀ a m : ℕ, (a,m) ∈ ([(12,17), (13,16), (9,18), (12,15), (12,14), (10,11)] : List (ℕ × ℕ)) →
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

def H4 : Prop :=
  ∀ a m : ℕ, (a,m) ∈ ([(9,21), (9,217), (10,16), (10,23), (11,20), (11,36), (11,441), (12,20), (12,21), (13,18), (13,19), (13,20), (13,55), (13,781)] : List (ℕ × ℕ)) →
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact h1 i j (by rw [h]; decide)
  · exact h3 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h3 i j (by rw [h]; decide)
  · exact h1 i j (by rw [h]; decide)
  · exact h2 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h1 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h1 i j (by rw [h]; decide)
  · exact h2 i j (by rw [h]; decide)
  · exact h2 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h2 i j (by rw [h]; decide)
  · exact h3 i j (by rw [h]; decide)
  · exact h3 i j (by rw [h]; decide)
  · exact h3 i j (by rw [h]; decide)
  · exact h1 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h1 i j (by rw [h]; decide)
  · exact h2 i j (by rw [h]; decide)
  · exact h1 i j (by rw [h]; decide)
  · exact h3 i j (by rw [h]; decide)
  · exact h2 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1
