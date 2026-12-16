import FortyEightGrowthMinimum

/-! Ordered products of column spaces. All b^n tuples are counted, with
repetitions and in their given order, exactly as in MIXED_GROWTH (6). -/
open Module
namespace RectangularH3.FortyEight
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
  {b n : ℕ} (D : Fin b → Submodule K A)

noncomputable def dimR (U : Submodule K A) : ℝ := finrank K U

theorem dimR_nonneg (U : Submodule K A) : 0 ≤ dimR U := Nat.cast_nonneg _

noncomputable def tupleRank (W : Submodule K A) (t : Fin n → Fin b) : ℝ :=
  dimR ((∏ i, D (t i)) * W)

theorem cons_tupleRank (W : Submodule K A) (u : Fin b × (Fin n → Fin b)) :
    tupleRank D W (Fin.consEquiv (fun _ : Fin (n+1) => Fin b) u) =
    tupleRank D (D u.1 * W) u.2 := by
  unfold tupleRank
  rw [Fin.prod_univ_succ]
  have heq : Fin.consEquiv (fun _ : Fin (n+1) => Fin b) u =
      Fin.cons (α := fun _ : Fin (n+1) => Fin b) u.1 u.2 := rfl
  rw [heq]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [mul_comm (D u.1), mul_assoc]

variable [FiniteDimensional K A] {D} {d : ℝ} {C W : Submodule K A}

theorem MinimalCode.iterate (h : MinimalCode D d C W) (hd : 0 ≤ d)
    (n : ℕ) (X : Submodule K A) :
    ∑ t : Fin n → Fin b, tupleRank D (X * W) t ≤ (b * d) ^ n * dimR (X * W) := by
  induction n generalizing X with
  | zero => simp [tupleRank]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin b)).sum_comp,
      Fintype.sum_prod_type]
    calc
      _ ≤ ∑ i, (b * d) ^ n * dimR (D i * (X * W)) := by
        apply Finset.sum_le_sum
        intro i _
        simp only [cons_tupleRank, ← mul_assoc]
        exact ih (D i * X)
      _ = (b * d) ^ n * colRank D (X * W) := by rw [← Finset.mul_sum]; rfl
      _ ≤ (b * d) ^ n * (b * d * dimR (X * W)) :=
        mul_le_mul_of_nonneg_left (h.multiplier X) (by positivity)
      _ = _ := by rw [pow_succ, ← mul_assoc]

/-- Unnormalized expectation bound, including when W is zero. -/
theorem MinimalCode.ordered (h : MinimalCode D d C W) (hd : 0 ≤ d) (n : ℕ) :
    ∑ t : Fin n → Fin b, tupleRank D W t ≤ (b : ℝ) ^ n * (d ^ n * dimR W) := by
  have hh := h.iterate hd n 1
  rwa [one_mul, mul_pow, mul_assoc] at hh

/-- A lower estimate for every actual subcode contradicts a successful box.
In particular no choice of a minimizing code, nor its iterative rank bound,
is required as input. -/
theorem mixed_code_exit (D : Fin b → Submodule K A) (C : Submodule K A)
    {p T A₀ P scale : ℝ} (hb : 0 < b) (hC : 0 < dimR C) (hs : 0 < scale)
    (htest : MixedTest n p (T / scale) (A₀ / scale) (dimR C / scale) (P / (b * dimR C)))
    (hcost : colRank D C ≤ P)
    (hlower : ∀ V : Submodule K A, V ≤ C →
      (b : ℝ) ^ n * (p * (T * (dimR V / dimR C) - A₀)) ≤
      ∑ t : Fin n → Fin b, tupleRank D V t) : False := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  apply mixed_exit_scaled hb' hC hs htest
  intro d hd
  obtain ⟨V, hv⟩ := exists_minimal D d C
  exact ⟨dimR V, dimR_nonneg _, le_of_mul_le_mul_left
    ((hlower V hv.1).trans (hv.ordered hd.le n)) (pow_pos hb' n), hv.budget.trans hcost⟩

#print axioms cons_tupleRank
#print axioms MinimalCode.iterate
#print axioms MinimalCode.ordered
#print axioms mixed_code_exit
end RectangularH3.FortyEight
