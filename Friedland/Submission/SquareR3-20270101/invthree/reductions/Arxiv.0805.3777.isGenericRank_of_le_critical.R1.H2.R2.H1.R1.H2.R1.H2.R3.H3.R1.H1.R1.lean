import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1
import Mathlib

open scoped Nat BigOperators
namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H1_R1

def H1 : Prop :=
  ∀ a m : ℕ, (a,m) ∈ ([(12,26), (11,23), (10,24)] : List (ℕ × ℕ)) →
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
  ∀ a m : ℕ, (a,m) ∈ ([(12,25), (13,23)] : List (ℕ × ℕ)) →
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
  ∀ a m : ℕ, (a,m) ∈ ([(13,24), (11,26)] : List (ℕ × ℕ)) →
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
  ∀ a m : ℕ, (a,m) ∈ ([(8,33), (8,34), (9,28), (9,41), (9,70), (10,36), (10,37), (10,76), (10,77), (11,31), (11,45), (11,60), (11,85), (11,144), (12,33), (12,34), (12,45), (12,46), (12,70), (12,71), (12,145), (12,146), (13,27), (13,30), (13,33), (13,36), (13,41), (13,48), (13,66), (13,83), (13,108), (13,153), (13,258)] : List (ℕ × ℕ)) →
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1.H1 := by
  intro h1 h2 h3 h4
  intro i j h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact h4 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h1 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h1 i j (by rw [h]; decide)
  · exact h3 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h2 i j (by rw [h]; decide)
  · exact h1 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h2 i j (by rw [h]; decide)
  · exact h3 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)
  · exact h4 i j (by rw [h]; decide)

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H3_R1_H1_R1
