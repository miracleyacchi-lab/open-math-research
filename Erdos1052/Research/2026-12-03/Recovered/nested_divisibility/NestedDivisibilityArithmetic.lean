import Mathlib

namespace Erdos1052NestedDivisibility

/-! Offline arithmetic bridge candidates. This is not an H2 submission.
The prime-forest and analytic (Matveev) parts have not been formalized here. -/

theorem mandatory_leaf_gap_cross (x : ℚ) (hx : 4 ≤ x) :
    3 * x * (x^3 + 1) < x^2 * (x+1) * (3*x-2) := by
  have h₁ : 0 < x := by linarith
  have h₂ : 0 < x-3 := by linarith
  have h₃ : 0 < x+1 := by linarith
  have hp : 0 < x*(x-3)*(x+1) := mul_pos (mul_pos h₁ h₂) h₃
  apply sub_pos.mp
  calc
    x^2 * (x+1) * (3*x-2) - 3*x*(x^3+1) = x*(x-3)*(x+1) := by ring
    _ > 0 := hp

theorem pure_packet_compression_cross (u v Q f : ℚ)
    (hQ : Q*(u+1)=v+1) (hf : f*Q*u=v) :
    f*(v+1)*u=v*(u+1) := by
  calc
    f*(v+1)*u = f*(Q*(u+1))*u := by rw [hQ]
    _ = (f*Q*u)*(u+1) := by ring
    _ = v*(u+1) := by rw [hf]

theorem transfer_squeeze (r x x' y y' : ℚ)
    (hr : 0 < r) (hx : 0 < x) (hx' : 0 ≤ x') (hy' : 0 < y')
    (hL : 1 + x' ≤ r*(1+x)) (hU : r*(1+y') ≤ 1+y) :
    -x < r-1 ∧ r-1 < y := by
  constructor
  · by_contra h
    have hle : r ≤ 1-x := by
      have h' := le_of_not_gt h
      linarith
    have hmul : r*(1+x) ≤ (1-x)*(1+x) :=
      mul_le_mul_of_nonneg_right hle (by linarith)
    have hs : 0 < x*x := mul_pos hx hx
    nlinarith
  · have hp : 0 < r*y' := mul_pos hr hy'
    nlinarith

theorem coprime_packet_collision (S T : Finset ℕ) (p : ℕ)
    (hd : Disjoint S T) (hp : p ∈ S) (hq : p ∈ T) : False := by
  exact (Finset.disjoint_left.mp hd) hp hq

theorem integer_constant_check : 2 * 30^5 * 32 * 2 < (2:ℕ)^32 := by
  norm_num

#print axioms mandatory_leaf_gap_cross
#print axioms pure_packet_compression_cross
#print axioms transfer_squeeze
#print axioms coprime_packet_collision
#print axioms integer_constant_check
end Erdos1052NestedDivisibility
