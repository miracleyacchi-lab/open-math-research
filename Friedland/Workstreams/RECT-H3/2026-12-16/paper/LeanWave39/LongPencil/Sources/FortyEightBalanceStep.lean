import FortyEightBalanceLP

/-! An optimal score has an active coordinate with nonpositive value
for every zero-sum test in the allowed direction space. -/
namespace RectangularH3.FortyEight
variable {I : Type*} [Fintype I] [Nonempty I]

theorem strict_step (v g : I → ℝ) (hv : ∀ i, v i ≤ 0)
    (hg : ∀ i, v i = 0 → g i < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, v i + ε * g i < 0 := by
  let f : I → ℝ := fun i => if 0 < g i then -v i / (2 * g i) else 1
  have hpos : ∀ i, 0 < f i := by
    intro i
    unfold f
    split
    · rename_i hi
      have hlt : v i < 0 := lt_of_le_of_ne (hv i) (fun e => (hg i e).not_ge hi.le)
      exact div_pos (neg_pos.mpr hlt) (by positivity)
    · exact zero_lt_one
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_min_image f Finset.univ_nonempty
  refine ⟨f j,hpos j,?_⟩
  intro i
  by_cases hi : 0 < g i
  · have h := hj i (Finset.mem_univ i)
    change f j ≤ (if 0 < g i then -v i / (2 * g i) else 1) at h
    rw [if_pos hi] at h
    have hm := (le_div_iff₀ (by positivity : 0 < 2 * g i)).mp h
    linarith only [hm,mul_pos (hpos j) hi]
  · by_cases e : v i = 0
    · rw [e,zero_add]
      exact mul_neg_of_pos_of_neg (hpos j) (hg i e)
    exact add_neg_of_neg_of_nonpos (lt_of_le_of_ne (hv i) e)
      (mul_nonpos_of_nonneg_of_nonpos (hpos j).le (le_of_not_gt hi))

theorem active_zero_sum (U : Submodule ℝ (I → ℝ)) (hc : ∀ c : ℝ, (fun _ => c) ∈ U)
    (v : I → ℝ) (hv : ∀ i, v i ≤ 0)
    (hopt : ∀ w : I → ℝ, w - v ∈ U → (∀ i, w i ≤ 0) → ∑ i, w i ≤ ∑ i, v i)
    (z : I → ℝ) (hz : z ∈ U) (hzero : ∑ i, z i = 0) :
    ∃ i, v i = 0 ∧ z i ≤ 0 := by
  by_contra! h
  obtain ⟨ε,_,hε⟩ := strict_step v (-z) hv (fun i e => neg_neg_of_pos (h i e))
  let w := v + ε • (-z)
  have hw : ∀ i, w i < 0 := hε
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image w Finset.univ_nonempty
  let u := w - (fun _ => w j)
  have hmem : u - v ∈ U := by
    unfold u w
    rw [sub_right_comm,add_sub_cancel_left]
    exact U.sub_mem (U.smul_mem ε (U.neg_mem hz)) (hc _)
  have hu : ∀ i, u i ≤ 0 := fun i => sub_nonpos.mpr (hj i (Finset.mem_univ i))
  have hsum := hopt u hmem hu
  change ∑ i, (w i - w j) ≤ ∑ i, v i at hsum
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  have he : ∑ i, w i = ∑ i, v i := by
    change ∑ i, (v i + ε * -z i) = ∑ i, v i
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_neg_distrib,hzero]
    simp
  rw [he] at hsum
  have hneg := mul_neg_of_pos_of_neg
    (show 0 < (Fintype.card I : ℝ) by exact_mod_cast Fintype.card_pos) (hw j)
  linarith only [hsum,hneg]

#print axioms strict_step
#print axioms active_zero_sum
end RectangularH3.FortyEight
