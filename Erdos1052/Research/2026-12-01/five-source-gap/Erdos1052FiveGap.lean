import Mathlib

/-! Arithmetic candidates for the five-source gap argument. These declarations
have not been compiled in the pinned environment. The forest-cut theorem is
proved on paper in README.md, not claimed as a formalized theorem here. -/
namespace Erdos1052FiveGap

def GapOK (c : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | S, t :: ts => t ≤ S + c ∧ GapOK c (S + t) ts

theorem gap_sum_bound (c S : ℕ) (ts : List ℕ) (h : GapOK c S ts) :
    S + ts.sum + c ≤ (S + c) * 2 ^ ts.length := by
  induction ts generalizing S with
  | nil => simp
  | cons t ts ih =>
    change t ≤ S + c ∧ GapOK c (S + t) ts at h
    have h' := ih (S + t) h.2
    have ht : S + t + c ≤ (S + c) * 2 := by omega
    simp only [List.sum_cons, List.length_cons]
    calc
      S + (t + ts.sum) + c = (S + t) + ts.sum + c := by omega
      _ ≤ (S + t + c) * 2 ^ ts.length := h'
      _ ≤ ((S + c) * 2) * 2 ^ ts.length := Nat.mul_le_mul_right _ ht
      _ = (S + c) * 2 ^ (ts.length + 1) := by rw [pow_succ]; ring

theorem coefficient_bound (H : ℕ) : 2 * 3 ^ H + 1 < 5 ^ (H + 1) := by
  induction H with
  | zero => norm_num
  | succ H ih =>
    change 2 * 3 ^ (H + 1) + 1 < 5 ^ ((H + 1) + 1)
    rw [pow_succ (3 : ℕ) H, pow_succ (5 : ℕ) (H + 1)]
    omega

theorem gap_step (S t c k : ℕ) (h : S + c ≤ c * 2 ^ k)
    (ht : t ≤ S + c) : S + t + c ≤ c * 2 ^ (k + 1) := by
  rw [pow_succ, ← Nat.mul_assoc]
  omega

end Erdos1052FiveGap

#print axioms Erdos1052FiveGap.gap_sum_bound
#print axioms Erdos1052FiveGap.coefficient_bound
#print axioms Erdos1052FiveGap.gap_step
