import FortyEightBalanceStep

/-! Balanced maximal minors: finite log optimization using every ordered
basis. For each subset a maximizing basis uses at most its uniform share
of that subset. Neither derivatives nor a full-spark assertion at the
limit are needed. -/
namespace RectangularH3.FortyEight
noncomputable section
variable {n N : ℕ}

def rowSum (n N : ℕ) : (Fin N → ℝ) →ₗ[ℝ] ((Fin n ↪ Fin N) → ℝ) where
  toFun d t := ∑ i, d (t i)
  map_add' u v := by funext t; simp [Finset.sum_add_distrib]
  map_smul' a v := by funext t; simp [Finset.mul_sum]

def selected (S : Finset (Fin N)) (t : Fin n ↪ Fin N) :=
  Finset.univ.filter fun i => t i ∈ S

theorem rowSum_constant (hn : 0 < n) (c : ℝ) : (fun _ => c) ∈ (rowSum n N).range := by
  refine ⟨fun _ => c/n,?_⟩
  funext t
  change (∑ _ : Fin n, c/n) = c
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]

def centered (S : Finset (Fin N)) (j : Fin N) : ℝ :=
  (if j ∈ S then (N:ℝ) else 0) - S.card

theorem centered_zero (S : Finset (Fin N)) : ∑ j, centered S j = 0 := by
  unfold centered
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
  simp [mul_comm]

theorem centered_apply (S : Finset (Fin N)) (t : Fin n ↪ Fin N) :
    rowSum n N (centered S) t = N * ((selected S t).card : ℝ) - n * (S.card : ℝ) := by
  change ∑ i, centered S (t i) = _
  unfold centered selected
  rw [Finset.sum_sub_distrib,← Finset.sum_filter]
  simp [mul_comm]

theorem balanced_minor_logs (hn : 0 < n) (hnN : n ≤ N)
    (w : (Fin n ↪ Fin N) → ℝ) :
    ∃ d : Fin N → ℝ, (∀ t : Fin n ↪ Fin N, w t + ∑ i, d (t i) ≤ 0) ∧
      ∀ S : Finset (Fin N), ∃ t : Fin n ↪ Fin N,
        w t + ∑ i, d (t i) = 0 ∧ N * (selected S t).card ≤ n * S.card := by
  have hN : 0 < N := hn.trans_le hnN
  have : Nonempty (Fin n ↪ Fin N) := ⟨Fin.castLEEmb hnN⟩
  let U := (rowSum n N).range
  have hc : ∀ c : ℝ, (fun _ => c) ∈ U := rowSum_constant hn
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image w Finset.univ_nonempty
  let u := w + (fun _ => -w j)
  have hu : u-w ∈ U := by unfold u; rw [add_sub_cancel_left]; exact hc _
  have hu' (t) : u t ≤ 0 := by
    change w t + -w j ≤ 0
    rw [← sub_eq_add_neg]
    exact sub_nonpos.mpr (hj t (Finset.mem_univ t))
  obtain ⟨v,hm,hv,hmax⟩ := log_maximum U w u hu hu'
  obtain ⟨d,hd⟩ := LinearMap.mem_range.mp hm
  have he (t : Fin n ↪ Fin N) : w t + ∑ i, d (t i) = v t := by
    change w t + rowSum n N d t = _
    rw [hd,Pi.sub_apply,add_sub_cancel]
  refine ⟨d,fun t => (he t).trans_le (hv t),?_⟩
  intro S
  have hopt (w' : (Fin n ↪ Fin N) → ℝ) (hw : w'-v ∈ U) (hw' : ∀ i, w' i ≤ 0) :
      ∑ i, w' i ≤ ∑ i, v i :=
    hmax w' (by simpa using U.add_mem hw hm) hw'
  have hz : ∑ t, rowSum n N (centered S) t = 0 := by
    change ∑ t : Fin n ↪ Fin N, ∑ i, centered S (t i) = 0
    rw [all_uniform hN,centered_zero]
    simp
  obtain ⟨t,ht,hq⟩ := active_zero_sum U hc v hv hopt _ (LinearMap.mem_range_self _ _) hz
  rw [centered_apply,sub_nonpos] at hq
  exact ⟨t,(he t).trans ht,by exact_mod_cast hq⟩

#print axioms centered_apply
#print axioms balanced_minor_logs
end
end RectangularH3.FortyEight
