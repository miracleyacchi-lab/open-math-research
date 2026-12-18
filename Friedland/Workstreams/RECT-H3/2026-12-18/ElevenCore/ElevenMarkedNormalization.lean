import ElevenSwapTransversality

namespace RectangularH3.ElevenCore
open Polynomial

def coeffCoordinates (n : ℕ) : Polynomial ℂ →ₗ[ℂ] (Fin n → ℂ) where
  toFun p i := p.coeff i.val
  map_add' p q := by ext i; simp
  map_smul' c p := by ext i; simp

theorem marked_coeff_independent {J : Type*} [Fintype J]
    (n : ℕ) (p : J → Polynomial ℂ)
    (hd : ∀ j, (p j).natDegree < n)
    (hi : LinearIndependent ℂ p) :
    LinearIndependent ℂ (fun j => coeffCoordinates n (p j)) := by
  classical
  rw [Fintype.linearIndependent_iff] at hi ⊢
  intro c hc j
  apply hi c _ j
  apply Polynomial.ext
  intro k
  by_cases hk : k < n
  · have he := congrFun hc (⟨k,hk⟩ : Fin n)
    simpa [coeffCoordinates, Finset.sum_apply, Polynomial.finset_sum_coeff] using he
  · simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_smul, Polynomial.coeff_zero]
    apply Finset.sum_eq_zero
    intro i _
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hd i; omega), smul_zero]

theorem marked_right_coordinates_independent
    (z : Fin 13 → ℂ) (hz : Function.Injective z) :
    LinearIndependent ℂ (fun j => coeffCoordinates 6 (markedRightPoly z j)) := by
  apply marked_coeff_independent
  · intro j
    cases j with
    | inl u => exact (original_degrees z).2
    | inr i =>
      exact (swappedScalar_degrees z
        ⟨markLeft i, by simp [leftNodes,markLeft]; omega⟩
        ⟨markRight i, by simp [rightNodes,markRight]⟩).2
  · exact marked_right_independent z hz

theorem marked_left_coordinates_independent
    (z : Fin 13 → ℂ) (hz : Function.Injective z) :
    LinearIndependent ℂ (fun j => coeffCoordinates 9 (markedLeftPoly z j)) := by
  apply marked_coeff_independent
  · intro j
    cases j with
    | inl u => exact (original_degrees z).1
    | inr i =>
      exact (swappedScalar_degrees z
        ⟨markLeft i, by simp [leftNodes,markLeft]; omega⟩
        ⟨markRight i, by simp [rightNodes,markRight]⟩).1
  · exact marked_left_independent z hz

#print axioms marked_left_coordinates_independent
end RectangularH3.ElevenCore
