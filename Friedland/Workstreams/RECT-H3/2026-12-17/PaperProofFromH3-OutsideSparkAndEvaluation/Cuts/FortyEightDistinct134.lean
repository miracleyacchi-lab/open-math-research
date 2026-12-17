import Mathlib.Algebra.BigOperators.Field
import FortyEightMixedExit133
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Basic

/-! The actual distinctness probability has the closed-form lower
bound used by the frozen FORTYEIGHT epsilon checker. -/
namespace RectangularH3.FortyEight
open scoped BigOperators
noncomputable section

private theorem product_one_sub_lower134 {I : Type*} (S : Finset I) (f : I → ℝ)
    (h : ∀ j ∈ S, 0 ≤ f j ∧ f j ≤ 1) :
    1 - (∑ j ∈ S, f j) ≤ ∏ j ∈ S, (1-f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hi' := h i (Finset.mem_insert_self i s)
    have h' (j : I) (hj : j ∈ s) := h j (Finset.mem_insert_of_mem hj)
    have hs : 0 ≤ ∑ j ∈ s, f j := Finset.sum_nonneg (fun j hj => (h' j hj).1)
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    calc
      _ ≤ (1-f i)*(1-∑ j ∈ s, f j) := by
        have hnon := mul_nonneg hi'.1 hs
        nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih h') (sub_nonneg.mpr hi'.2)

theorem distinct_probability_union_bound134 {n b : ℕ} (hb : 0 < b) (hnb : n ≤ b) :
    1 - ((n*(n-1) : ℕ) : ℝ)/(2*(b : ℝ)) ≤ distinctProbability133 ℝ n b := by
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have h (i : ℕ) (hi : i ∈ Finset.range n) : (i : ℝ) ≤ b :=
    Nat.cast_le.mpr ((Finset.mem_range.mp hi).le.trans hnb)
  have he : distinctProbability133 ℝ n b =
      ∏ i ∈ Finset.range n, (1 - (i : ℝ)/b) := by
    unfold distinctProbability133
    rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod]
    calc
      _ = ∏ i ∈ Finset.range n, (((b-i : ℕ) : ℝ) / b) := by
        rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_range]
      _ = _ := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [Nat.cast_sub ((Finset.mem_range.mp hi).le.trans hnb)]
        rw [sub_div,div_self hb'.ne']
  have hsum : (∑ i ∈ Finset.range n, (i : ℝ)/b) = ((n*(n-1) : ℕ) : ℝ)/(2*(b : ℝ)) := by
    rw [←Finset.sum_div, ←Nat.cast_sum]
    have h' : ((∑ i ∈ Finset.range n, i : ℕ) : ℝ)*2 = ((n*(n-1) : ℕ) : ℝ) := by
      exact_mod_cast Finset.sum_range_id_mul_two n
    rw [← h']
    field_simp [hb'.ne']
  rw [he,←hsum]
  exact product_one_sub_lower134 (Finset.range n) (fun i => (i : ℝ)/b)
    (fun i hi => ⟨div_nonneg (Nat.cast_nonneg _) hb'.le,
      (div_le_iff₀ hb').mpr (by simpa only [one_mul] using h i hi)⟩)

theorem distinct_probability_box_lower134 {n b : ℕ} {base : ℝ}
    (hb : 0 < b) (hnb : n ≤ b) (hbase : 0 < base) (hbaseUpper : base ≤ b) :
    1 - ((n*(n-1) : ℕ) : ℝ)/(2*base) ≤ distinctProbability133 ℝ n b := by
  refine le_trans ?_ (distinct_probability_union_bound134 hb hnb)
  apply sub_le_sub_left
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (mul_pos (by norm_num) hbase) (mul_le_mul_of_nonneg_left hbaseUpper (by norm_num))

#print axioms distinct_probability_union_bound134
#print axioms distinct_probability_box_lower134
end
end RectangularH3.FortyEight
