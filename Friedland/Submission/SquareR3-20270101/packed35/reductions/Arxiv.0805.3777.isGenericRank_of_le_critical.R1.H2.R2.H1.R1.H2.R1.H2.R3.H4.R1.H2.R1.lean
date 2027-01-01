import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H4_R1
import Mathlib

open scoped Nat BigOperators
namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H4_R1_H2_R1

def H1 : Prop :=
  ∀ a m : ℕ, (a,m) ∈ ([(14,20), (15,15), (14,15)] : List (ℕ × ℕ)) →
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
  ∀ a m : ℕ, (a,m) ∈ ([(17,18), (14,17)] : List (ℕ × ℕ)) →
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
  ∀ a m : ℕ, (a,m) ∈ ([(14,18), (15,17), (14,16), (14,14)] : List (ℕ × ℕ)) →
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
  ∀ a m : ℕ, 14 ≤ a → a ≤ m →
    (m < a+2 ∨ ((a)*(m)*(m) ⌈/⌉ ((a)+(m)+(m)-2)) < ((a)*(m-2)*(m-2) ⌈/⌉ ((a)+(m-2)+(m-2)-2))+a) →
    m ≤ a+a*(a-2)*(a-2)+1 →
    (a,m) ∉ ([(14,21), (14,22), (14,23), (14,26), (15,26), (16,20), (17,35), (18,21), (18,26), (18,28), (19,23), (20,20), (20,21), (20,34), (21,23), (21,26), (22,25), (22,26), (23,23), (23,24), (23,26)] : List (ℕ × ℕ)) →
    (a,m) ∉ ([(14,20), (15,15), (14,15)] : List (ℕ × ℕ)) →
    (a,m) ∉ ([(17,18), (14,17)] : List (ℕ × ℕ)) →
    (a,m) ∉ ([(14,18), (15,17), (14,16), (14,14)] : List (ℕ × ℕ)) →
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H4_R1.H2 := by
  intro h1 h2 h3 h4 a m ha hm hstep hcap hn
  by_cases h5 : (a,m) ∈ ([(14,20), (15,15), (14,15)] : List (ℕ × ℕ))
  · exact h1 a m h5
  by_cases h6 : (a,m) ∈ ([(17,18), (14,17)] : List (ℕ × ℕ))
  · exact h2 a m h6
  by_cases h7 : (a,m) ∈ ([(14,18), (15,17), (14,16), (14,14)] : List (ℕ × ℕ))
  · exact h3 a m h7
  exact h4 a m ha hm hstep hcap hn h5 h6 h7

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R3_H4_R1_H2_R1
