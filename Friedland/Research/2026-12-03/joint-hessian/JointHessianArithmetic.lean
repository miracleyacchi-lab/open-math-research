import Mathlib

/-! Offline arithmetic supplement. Not kernel checked in the producing session.
The incidence geometry is NOT formalized here. -/
namespace FriedlandJointHessian

def orthTerm (d h k : ℤ) : ℤ := 2*d*k + 2*k*(h-k) - k*(k+1)

theorem orthTerm_step (d h k : ℤ) :
    orthTerm d h (k+1) - orthTerm d h k = 2*(d+h-3*k-2) := by
  unfold orthTerm
  ring

theorem orthTerm_strict (d h k : ℤ) (hd : k+1 ≤ d) (hh : 2*(k+1) ≤ h) :
    orthTerm d h k < orthTerm d h (k+1) := by
  have hs := orthTerm_step d h k
  linarith

theorem joint_budget_obstruction (D k m : ℤ) (hdim : k*(D-k)-1 ≥ 2*m) :
    2*m < k*(D-k) := by omega

theorem triple_budget_obstruction (B m : ℤ) (hdim : B-1 ≥ 3*m) :
    3*m < B := by omega

theorem exceptional_rank_two_excluded (D r : ℤ) (hr : D ≤ r) :
    2*D-4 < 2*(r-1) := by omega

theorem last_step_bridge (k p T : ℕ) (hpk : p ≤ k) (hk : k ≤ T)
    (h : p < k → T ≤ p) : p = k := by
  by_contra hn
  have hp : p < k := by omega
  have ht := h hp
  omega

theorem rank_one_joint_excluded (r a b c : ℕ) (h : a + min b c ≤ r)
    (ha : a ≤ r) : min b c ≤ r-a := by omega

theorem ordered_budget_expansion (x y : ℤ) :
    (4+x)*(4+x+y)^2 - ((4+x)+(4+x+y)-2)*((4+x)+2*(4+x+y)-2) =
    x^3+2*x^2*y+6*x^2+x*y^2+9*x*y+10*x+2*y^2+10*y+4 := by ring

end FriedlandJointHessian
