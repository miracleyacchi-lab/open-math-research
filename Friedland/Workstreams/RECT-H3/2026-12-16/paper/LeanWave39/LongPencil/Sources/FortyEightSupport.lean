import FortyEightUniform

/-! The FORTYEIGHT §3 moving-support improvement. Each lost label is
charged only in its own column. All quantities are real scalar ranks. -/
namespace RectangularH3.FortyEight

variable {b n : ℕ}

noncomputable def gain (n b : ℕ) (ξ B H N : ℝ) : ℝ :=
  (1 - ξ * n * (H / b)) * min B N - n * (N / b)

noncomputable def cost (n b : ℕ) (K H : ℝ) : ℝ := K * n * (H / b)

/-- First count in the distinct tuples and charge zero elsewhere. -/
theorem distinct_aggregate (hb : 0 < b) (cuts lost : Fin b → ℝ)
    (f : (Fin n → Fin b) → ℝ) (hf : ∀ t, 0 ≤ f t) {ξ B H K S : ℝ}
    (hh : ∑ j, cuts j = H) (hl : ∑ j, lost j = S)
    (hr : ∀ t : Fin n ↪ Fin b, (1 - ξ * ∑ i, cuts (t i)) * min B S -
      (∑ i, lost (t i)) - K * (∑ i, cuts (t i)) ≤ f t) :
    entries n b * (gain n b ξ B H S - cost n b K H) ≤ ∑ t, f t := by
  apply le_trans _ (distinct_le_all f hf)
  have h := Finset.sum_le_sum (s := Finset.univ) fun t _ => hr t
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    all_uniform hb, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hh, hl] at h
  unfold gain cost
  convert h using 1
  unfold entries
  ring

/-- At a positive gain the loss nS/b scales with the actual support S;
using nN/b before scaling by v/ρ would be too weak. -/
theorem support_gain {ξ B H N S z : ℝ} (hB : 0 ≤ B) (hN : 0 < N)
    (hsn : 0 ≤ S) (hs : S ≤ N) (hz : N * z ≤ S) (ht : 0 < gain n b ξ B H N) :
    gain n b ξ B H N * z ≤ gain n b ξ B H S := by
  have hp : 0 ≤ 1 - ξ * n * (H / b) := by
    by_contra! h
    have h₁ := mul_nonpos_of_nonpos_of_nonneg h.le (le_min hB hN.le : 0 ≤ min B N)
    have h₂ : 0 ≤ (n : ℝ) * (N / b) := by positivity
    unfold gain at ht
    linarith only [ht, h₁, h₂]
  · have hrat : S / N ≤ 1 := (div_le_one hN).mpr hs
    have hmin : min B N * (S / N) ≤ min B S := by
      apply le_min
      · exact (mul_le_of_le_one_right (le_min hB hN.le) hrat).trans (min_le_left _ _)
      · exact (mul_le_mul_of_nonneg_right (min_le_right B N)
          (div_nonneg hsn hN.le)).trans_eq (mul_div_cancel₀ _ hN.ne')
    calc
      _ ≤ gain n b ξ B H N * (S / N) :=
        mul_le_mul_of_nonneg_left ((le_div_iff₀ hN).mpr (by rwa [mul_comm])) ht.le
      _ = (1 - ξ * n * (H / b)) * (min B N * (S / N)) - n * (S / b) := by
        unfold gain
        have he : (N / b) * (S / N) = S / b := by
          rw [div_mul_eq_mul_div, mul_div_cancel₀ _ hN.ne']
        rw [sub_mul, mul_assoc, mul_assoc (n:ℝ), he]
      _ ≤ _ := sub_le_sub (mul_le_mul_of_nonneg_left hmin hp) le_rfl

#print axioms distinct_aggregate
#print axioms support_gain
end RectangularH3.FortyEight
