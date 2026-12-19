import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Contact flag telescoping. Indices are zero-based: Δ 0 is the first
width w, Δ K is the terminal zero, and D i is the sum of the first i
contact planes. Only positive weights need the exact independence input. -/
namespace RectangularH3.FortyEight.SmallWide
open scoped BigOperators

theorem fan_contact_shift_sum357 (Δ : ℕ → ℝ) (K : ℕ) :
    (∑ i ∈ Finset.range K, Δ (i+1)) =
      (∑ i ∈ Finset.range K, Δ i)+Δ K-Δ 0 := by
  induction K with
  | zero => simp
  | succ k ih =>
    simp only [Finset.sum_range_succ]
    rw [ih]
    ring

theorem fan_contact_weight_sum357 (Δ : ℕ → ℝ) (K : ℕ) :
    (∑ i ∈ Finset.range K, (Δ i-Δ (i+1))*(i:ℝ)) =
      (∑ i ∈ Finset.range K, Δ (i+1))-(K:ℝ)*Δ K := by
  induction K with
  | zero => simp
  | succ k ih =>
    simp only [Finset.sum_range_succ, Nat.cast_succ]
    rw [ih]
    ring

/-- Apply the exact contact-span input only where the actual graded
filtration gives it a positive weight; no estimate on zero-weight terms
is needed (in particular not when intersections vanish early). -/
theorem fan_contact_zero_loss_layer_sum357
    (K : ℕ) (Δ D : ℕ → ℝ) (w g H m d : ℝ)
    (hΔfirst : Δ 0=w) (hΔlast : Δ K=0)
    (hΔtotal : (∑ i ∈ Finset.range K, Δ i)=w+g)
    (hΔmon : ∀ i<K, Δ (i+1)≤Δ i)
    (hExact : ∀ i<K, Δ (i+1)<Δ i → (i:ℝ)*m≤D i)
    (hgraded : (∑ i ∈ Finset.range K, (Δ i*D i+Δ (i+1)*(H-D i)))≤d) :
    g*H+g*m≤d := by
  have hg := fan_contact_shift_sum357 Δ K
  rw [hΔfirst,hΔlast,hΔtotal] at hg
  have hg' : (∑ i ∈ Finset.range K, Δ (i+1)) = g := by linarith only [hg]
  have hwgt := fan_contact_weight_sum357 Δ K
  rw [hg',hΔlast,mul_zero,sub_zero] at hwgt
  have hm : g*m≤∑ i ∈ Finset.range K, (Δ i-Δ (i+1))*D i := by
    calc
      g*m = ∑ i ∈ Finset.range K, ((Δ i-Δ (i+1))*(i:ℝ))*m := by
        rw [← Finset.sum_mul,hwgt]
      _ ≤ _ := Finset.sum_le_sum fun i hi => by
        have hiK := Finset.mem_range.mp hi
        rcases lt_or_eq_of_le (hΔmon i hiK) with hlt | heq
        · rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hExact i hiK hlt) (sub_nonneg.mpr hlt.le)
        · simp [heq]
  have hfactor (i : ℕ) : Δ i*D i+Δ (i+1)*(H-D i) =
      Δ (i+1)*H+(Δ i-Δ (i+1))*D i := by ring
  simp_rw [hfactor] at hgraded
  rw [Finset.sum_add_distrib,← Finset.sum_mul,hg'] at hgraded
  linarith only [hm,hgraded]

#print axioms fan_contact_shift_sum357
#print axioms fan_contact_weight_sum357
#print axioms fan_contact_zero_loss_layer_sum357
end RectangularH3.FortyEight.SmallWide
