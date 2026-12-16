import FortyEightSupport
import FortyEightProbability
import FortyEightGrowthIterate

/-! From evaluation on the nonowner support for one tuple at a time to a
contradiction for an actual diagonal code. No moment hypothesis remains. -/
namespace RectangularH3.FortyEight

theorem MixedTest.gain_pos {n : ℕ} {p T A ρ U : ℝ} (h : MixedTest n p T A ρ U) :
    0 < T := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hpos, hle, _⟩ := h.bounds
  exact hpos.trans_le hle

/-- Loss estimate before averaging; the rank of the product space and
that of its restriction are deliberately kept separate. -/
theorem tuple_lower {B Bp K R h S l F : ℝ}
    (hB : 0 < B) (hp : 0 ≤ Bp) (hk : 0 ≤ K) (hr : 0 ≤ R)
    (hh : 0 ≤ h) (hS : 0 ≤ S) (hl : 0 ≤ l)
    (hprod : B - Bp * h ≤ R) (heval : min R (S - l - K * h) ≤ F) :
    (1 - Bp / B * h) * min B S - l - K * h ≤ F := by
  apply le_trans _ heval
  have hmin := le_min hB.le hS
  apply le_min
  · apply le_trans (sub_le_self _ (mul_nonneg hk hh))
    apply le_trans (sub_le_self _ hl)
    by_cases hs : 0 ≤ 1 - Bp / B * h
    · apply le_trans (mul_le_mul_of_nonneg_left (min_le_left B S) hs)
      apply le_trans _ hprod
      rw [sub_mul, one_mul, mul_right_comm, div_mul_cancel₀ _ hB.ne']
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hs) hmin).trans hr
  · have hs : 1 - Bp / B * h ≤ 1 := sub_le_self _ (by positivity)
    exact sub_le_sub (sub_le_sub ((mul_le_of_le_one_left hmin hs).trans
      (min_le_right B S)) le_rfl) le_rfl

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A] [FiniteDimensional K A]
  {b n : ℕ}

theorem mixed_product_exit (D : Fin b → Submodule K A) (C : Submodule K A)
    (cuts : Fin b → ℝ) (R : (Fin n ↪ Fin b) → ℝ)
    {B Bp H Kmax P N scale : ℝ} (hb : 0 < b) (hC : 0 < dimR C)
    (hs : 0 < scale) (hB : 0 < B) (hp : 0 ≤ Bp) (hk : 0 ≤ Kmax) (hN : 0 < N)
    (hc : ∀ j, 0 ≤ cuts j) (hh : ∑ j, cuts j = H)
    (hr : ∀ t, 0 ≤ R t)
    (hprod : ∀ t : Fin n ↪ Fin b, B - Bp * ∑ i, cuts (t i) ≤ R t)
    (htest : MixedTest n (distinctProb n b) (gain n b (Bp / B) B H N / scale)
      (cost n b Kmax H / scale) (dimR C / scale) (P / (b * dimR C)))
    (hcost : colRank D C ≤ P)
    (heval : ∀ V : Submodule K A, V ≤ C → ∃ lost : Fin b → ℝ,
       (∀ j, 0 ≤ lost j) ∧ (∑ j, lost j) ≤ N ∧ N * (dimR V / dimR C) ≤ ∑ j, lost j ∧
       ∀ t : Fin n ↪ Fin b, min (R t)
         ((∑ j, lost j) - (∑ i, lost (t i)) - Kmax * ∑ i, cuts (t i)) ≤
         tupleRank D V t) : False := by
  apply mixed_code_exit D C hb hC hs htest hcost
  intro V hv
  obtain ⟨lost, hl, hS, hsupport, he⟩ := heval V hv
  have hsn := Finset.sum_nonneg (s := Finset.univ) fun j _ => hl j
  have ht := (div_pos_iff_of_pos_right hs).mp htest.gain_pos
  have hsg := support_gain hB.le hN hsn hS hsupport ht
  have htu (t : Fin n ↪ Fin b) :=
    tuple_lower hB hp hk (hr t) (Finset.sum_nonneg fun i _ => hc (t i)) hsn
      (Finset.sum_nonneg fun i _ => hl (t i)) (hprod t) (he t)
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  rw [← mul_assoc, distinctProb, mul_div_cancel₀ _ (pow_pos hb' n).ne']
  exact (mul_le_mul_of_nonneg_left (sub_le_sub hsg le_rfl) entries_nonneg).trans
    (distinct_aggregate hb cuts lost (tupleRank D V) (fun _ => dimR_nonneg _) hh rfl htu)

#print axioms tuple_lower
#print axioms mixed_product_exit
end RectangularH3.FortyEight
