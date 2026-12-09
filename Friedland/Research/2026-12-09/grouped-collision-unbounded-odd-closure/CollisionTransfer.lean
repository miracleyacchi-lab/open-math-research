import Mathlib

/- Elementary identities only; this draft has not been compiled. -/
namespace FriedlandCollisionDraft

theorem cross_cancel {K : Type*} [AddCommGroup K] (a b c : K)
    (h₁ : a + c = 0) (h₂ : b + c = 0) : a - b = 0 := by
  exact sub_eq_zero.mpr (add_right_cancel (h₁.trans h₂.symm))

theorem internal_budget (v k L ePrev eNext eps : ℤ)
    (h : 2 * v - k * L = eNext - ePrev) :
    2 * v - k * L + (ePrev + eps) = eNext + eps := by
  linarith

theorem terminal_budget (v k L ePrev eps slack : ℤ)
    (h : 2 * v - k * L = -slack - ePrev) (hε : eps ≤ slack) :
    2 * v - k * L + (ePrev + eps) ≤ 0 := by
  linarith

end FriedlandCollisionDraft
