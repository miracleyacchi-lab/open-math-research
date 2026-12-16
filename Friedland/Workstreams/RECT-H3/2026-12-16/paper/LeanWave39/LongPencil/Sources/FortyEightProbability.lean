import FortyEightUniform

/-! Exact distinct-tuple probability and the box lower estimate. -/
namespace RectangularH3.FortyEight
variable {n b : ℕ}

theorem entries_succ (n b : ℕ) :
    entries (n+1) b = ((b-n : ℕ) : ℝ) * entries n b := by
  classical
  have h : Fintype.card (Fin (n+1) ↪ Fin b) =
      (b-n) * Fintype.card (Fin n ↪ Fin b) := by
    rw [Fintype.card_congr (Equiv.embeddingCongr (finSuccEquiv n) (Equiv.refl (Fin b))),
      Fintype.card_congr (Function.Embedding.optionEmbeddingEquiv (Fin n) (Fin b)),
      Fintype.card_sigma]
    simp only [Fintype.card_compl_set, Fintype.card_range, Fintype.card_fin,
      Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, mul_comm]
  unfold entries
  exact_mod_cast h

theorem distinctProb_le_one (hb : 0 < b) (n : ℕ) : distinctProb n b ≤ 1 := by
  have h := Fintype.card_le_of_injective (fun t : Fin n ↪ Fin b => (t : Fin n → Fin b))
    Function.Embedding.coe_injective
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  apply (div_le_one (by positivity : 0 < (b:ℝ)^n)).mpr
  unfold entries
  exact_mod_cast h

theorem distinctProb_step (hb : 0 < b) (n : ℕ) :
    distinctProb n b - (n : ℝ) / b ≤ distinctProb (n+1) b := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hπ : 0 ≤ distinctProb n b := div_nonneg entries_nonneg (by positivity)
  have hfrac : 1 - (n : ℝ) / b ≤ ((b-n : ℕ):ℝ) / b := by
    rw [← div_self hb'.ne', ← sub_div]
    apply div_le_div_of_nonneg_right _ hb'.le
    by_cases h : n ≤ b
    · exact le_of_eq (Nat.cast_sub h).symm
    · have hh : (b:ℝ) ≤ n := by exact_mod_cast le_of_not_ge h
      exact (sub_nonpos.mpr hh).trans (Nat.cast_nonneg _)
  calc _ ≤ (1 - (n : ℝ) / b) * distinctProb n b := by
          linarith only [mul_le_of_le_one_right (by positivity : 0 ≤ (n:ℝ) / b)
            (distinctProb_le_one hb n)]
       _ ≤ ((b-n : ℕ):ℝ) / b * distinctProb n b := mul_le_mul_of_nonneg_right hfrac hπ
       _ = _ := by unfold distinctProb; rw [entries_succ, pow_succ, div_mul_div_comm, mul_comm (b:ℝ)]

theorem distinctProb_lower (hb : 0 < b) (n : ℕ) :
    1 - n * ((n:ℝ) - 1) / (2 * b) ≤ distinctProb n b := by
  induction n with
  | zero =>
    simp [distinctProb, entries]
  | succ n ih =>
    apply le_trans _ (distinctProb_step hb n)
    apply le_trans _ (sub_le_sub ih (le_rfl : (n:ℝ) / b ≤ n / b))
    push_cast
    exact le_of_eq (by ring)

#print axioms entries_succ
#print axioms distinctProb_le_one
#print axioms distinctProb_step
#print axioms distinctProb_lower
end RectangularH3.FortyEight
