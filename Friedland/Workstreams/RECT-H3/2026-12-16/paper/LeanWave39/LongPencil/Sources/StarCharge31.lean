import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The missing rank is at most triangular in the one-label cost.
    Each proper intermediate span has a nonzero crossed mark in the
    intersection of two different enlargements. Submodularity is strict
    at this pair; symmetry spreads the rank drop to the next step. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [FiniteDimensional 𝕜 V] {r w : ℕ}

theorem star_charge31 (A : Finset (Fin r) → Submodule 𝕜 V)
    (T : Fin r → Submodule 𝕜 V)
    (hi : ∀ I i, A (insert i I) = A I ⊔ T i)
    (hu : ∀ I i j, i ∉ I → j ∉ I →
      finrank 𝕜 (A (insert i I)) = finrank 𝕜 (A (insert j I)))
    (hc : ∀ I, A I ≠ ⊤ → ∃ i j, i ∉ I ∧ j ∉ I ∧ j ≠ i ∧
      A I < A (insert i I) ⊓ A (insert j I))
    (I : Finset (Fin r))
    (hw : ∀ i, i ∉ I → finrank 𝕜 (A (insert i I)) ≤ finrank 𝕜 (A I) + w) :
    2 * finrank 𝕜 V ≤ 2 * finrank 𝕜 (A I) + w * (w + 1) := by
  induction w generalizing I with
  | zero =>
    by_cases ht : A I = ⊤
    · rw [ht,finrank_top]
      exact Nat.le_add_right _ _
    obtain ⟨i,j,h₁,_,_,hh⟩ := hc I ht
    have he := Submodule.finrank_lt_finrank_of_lt (hh.trans_le inf_le_left)
    have h := hw i h₁
    omega
  | succ w ih =>
    by_cases ht : A I = ⊤
    · rw [ht,finrank_top]
      exact Nat.le_add_right _ _
    obtain ⟨i,j,h₁,h₂,h₃,hh⟩ := hc I ht
    have h₄ : j ∉ insert i I := by simp [h₂,h₃]
    have h₅ := hw i h₁
    have h₆ := hw j h₂
    have hm := Submodule.finrank_sup_add_finrank_inf_eq (A (insert i I)) (A (insert j I))
    have he : A (insert i I) ⊔ A (insert j I) = A (insert j (insert i I)) := by
      rw [hi,hi,hi,hi]
      simp only [sup_left_comm,sup_comm,sup_left_idem]
    rw [he] at hm
    have hlt := Submodule.finrank_lt_finrank_of_lt hh
    have hn (l) (hl : l ∉ insert i I) :
        finrank 𝕜 (A (insert l (insert i I))) ≤ finrank 𝕜 (A (insert i I)) + w := by
      rw [hu _ _ j hl h₄]
      omega
    have h := ih _ hn
    rw [Nat.add_mul w 1 (w+1+1), Nat.mul_add w (w+1) 1, one_mul, mul_one]
    omega

#print axioms star_charge31
end
end RectangularH3.FortyEight
