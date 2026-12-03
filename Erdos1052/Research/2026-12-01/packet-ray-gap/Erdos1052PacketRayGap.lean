import Mathlib

/-! Arithmetic candidates for the finite chain gap certificates.
These declarations have not been compiled in the current environment.
No statement here asserts the complete forest lifting or the original H2. -/
namespace Erdos1052PacketRayGap

theorem parent_tail_le {p q : ℚ} (hp : 1 < p) (hq : 2*p-1 ≤ q) :
    (q+1)/(q-1) ≤ p/(p-1) := by
  have hq' : 1 < q := by linarith
  apply (div_le_div_iff₀ (by linarith : 0 < q-1)
    (by linarith : 0 < p-1)).2
  nlinarith

theorem skipped_parent_bound {F c q : ℚ} (hF : 0 ≤ F)
    (hc : 0 < c) (hq : c+1 ≤ q) :
    F*((q+1)/(q-1)) ≤ F*((c+2)/c) := by
  have hq' : 0 < q-1 := by linarith
  apply mul_le_mul_of_nonneg_left _ hF
  apply (div_le_div_iff₀ hq' hc).2
  nlinarith

theorem residual_gap_identity {T x : ℚ} (hx : 0 < x) :
    T - T*x/(x+1) = T/(x+1) := by
  have hn : x+1 ≠ 0 := by linarith
  field_simp [hn] <;> ring

theorem residual_gap_lt {T x δ : ℚ} (hT : 0 < T) (hx : 0 < x)
    (hδ : T/x ≤ δ) : T - T*x/(x+1) < δ := by
  rw [residual_gap_identity hx]
  exact lt_of_lt_of_le (by
    apply (div_lt_div_iff₀ (by linarith : 0 < x+1) hx).2
    nlinarith) hδ

#print axioms parent_tail_le
#print axioms skipped_parent_bound
#print axioms residual_gap_identity
#print axioms residual_gap_lt
end Erdos1052PacketRayGap
