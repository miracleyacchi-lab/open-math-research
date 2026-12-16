import FortyEightMixedExit
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Distinct-column averaging without a stochastic independence assumption. -/
namespace RectangularH3.FortyEight

variable {b n : ℕ}

noncomputable def entries (n b : ℕ) : ℝ := Fintype.card (Fin n ↪ Fin b)

noncomputable def distinctProb (n b : ℕ) : ℝ := entries n b / (b : ℝ)^n

theorem entries_nonneg : 0 ≤ entries n b := Nat.cast_nonneg _

theorem one_uniform (hb : 0 < b) (i : Fin n) (f : Fin b → ℝ) :
    ∑ t : Fin n ↪ Fin b, f (t i) = entries n b * ((∑ j, f j) / b) := by
  let E := fun j : Fin b => ∑ t : Fin n ↪ Fin b, if t i = j then (1:ℝ) else 0
  have hconst (j k : Fin b) : E j = E k := by
    unfold E
    rw [← (Equiv.embeddingCongr (Equiv.refl (Fin n)) (Equiv.swap j k)).sum_comp
      (fun t : Fin n ↪ Fin b => if t i = k then (1:ℝ) else 0)]
    apply Finset.sum_congr rfl
    intro t _
    change (if t i = j then (1:ℝ) else 0) =
      (if Equiv.swap j k (t i) = k then (1:ℝ) else 0)
    simp only [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have he (j : Fin b) : E j = entries n b / b := by
    apply (eq_div_iff hb'.ne').mpr
    calc E j * b = ∑ _ : Fin b, E j := by simp [mul_comm]
         _ = ∑ k, E k := Finset.sum_congr rfl fun k _ => hconst j k
         _ = entries n b := by
            unfold E entries
            rw [Finset.sum_comm]
            simp
  calc
    _ = ∑ t : Fin n ↪ Fin b, ∑ j, (if t i = j then (1:ℝ) else 0) * f j := by
      simp [ite_mul]
    _ = ∑ j, E j * f j := by
      rw [Finset.sum_comm]
      simp only [E, Finset.sum_mul]
    _ = _ := by simp_rw [he]; rw [← Finset.mul_sum]; ring

theorem all_uniform (hb : 0 < b) (f : Fin b → ℝ) :
    ∑ t : Fin n ↪ Fin b, ∑ i, f (t i) = entries n b * n * ((∑ j, f j) / b) := by
  rw [Finset.sum_comm]
  simp_rw [one_uniform hb]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem distinct_le_all (f : (Fin n → Fin b) → ℝ) (hf : ∀ t, 0 ≤ f t) :
    ∑ t : Fin n ↪ Fin b, f t ≤ ∑ t : Fin n → Fin b, f t := by
  let g : (Fin n ↪ Fin b) ↪ (Fin n → Fin b) := ⟨_, Function.Embedding.coe_injective⟩
  have h := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.map g) hf
  rwa [Finset.sum_map] at h

#print axioms one_uniform
#print axioms all_uniform
#print axioms distinct_le_all
end RectangularH3.FortyEight
