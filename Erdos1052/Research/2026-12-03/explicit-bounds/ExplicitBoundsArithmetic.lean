import Mathlib

/-! Elementary arithmetic candidates for the explicit-bound report.
This is not a formalization of the complete forest or H2. Uncompiled. -/
namespace Erdos1052ExplicitBounds

/-- The scaled rational gap is bounded below by one positive integer unit. -/
theorem prefix_gap_of_scaled (R F m : ℚ) (z : ℤ)
    (hm : 0 < m) (hF : 0 ≤ F) (hz : 0 < z)
    (heq : (R-F)*m = F*(z : ℚ)) : F/m ≤ R-F := by
  have hz1 : (1 : ℚ) ≤ (z : ℚ) := by
    exact_mod_cast (show (1 : ℤ) ≤ z by omega)
  apply (div_le_iff₀ hm).2
  calc
    F = F*1 := by ring
    _ ≤ F*(z : ℚ) := mul_le_mul_of_nonneg_left hz1 hF
    _ = (R-F)*m := heq.symm

/-- A bound for the next local charge gives a doubling recurrence. -/
theorem charge_step (s w c : ℕ) (h : w ≤ s+c) : s+w ≤ 2*s+c := by
  omega

/-- Uniform additive bounds in a doubling recurrence. -/
theorem doubling_bound (E : ℕ → ℕ) (c : ℕ)
    (h : ∀ j, E (j+1) ≤ 2*E j+c) : ∀ j, E j+c ≤ 2^j*(E 0+c) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      E (j+1)+c ≤ 2*(E j+c) := by have h' := h j; omega
      _ ≤ 2*(2^j*(E 0+c)) := Nat.mul_le_mul_left 2 ih
      _ = 2^(j+1)*(E 0+c) := by rw [pow_succ]; ring

/-- Middle case in the positive-charge gap proof. -/
theorem ratio_gap (A z delta : ℚ) (hd : 0 < delta)
    (hz : 0 ≤ z) (hz' : z ≤ delta) (hz1 : z ≤ 1)
    (hA : 1+2*delta < A) : delta/2 < A/(1+z)-1 := by
  have hden : 0 < 1+z := by linarith
  have hmul : (delta/2)*(1+z) ≤ delta := by
    nlinarith [mul_nonneg (le_of_lt hd) (sub_nonneg.mpr hz1)]
  have hlt : delta/2+1 < A/(1+z) := by
    apply (lt_div_iff₀ hden).2
    nlinarith
  linarith

/-- Count of packets whose gap is at least the reciprocal of a fixed integer. -/
theorem small_packet_count (B D : ℕ) (hD : 0 < D)
    (h : (B : ℚ)/(D : ℚ) < 1) : B < D := by
  have hd : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD
  have h' := (div_lt_iff₀ hd).1 h
  exact_mod_cast (show (B : ℚ) < (D : ℚ) by simpa using h')

#print axioms prefix_gap_of_scaled
#print axioms charge_step
#print axioms doubling_bound
#print axioms ratio_gap
#print axioms small_packet_count
end Erdos1052ExplicitBounds
