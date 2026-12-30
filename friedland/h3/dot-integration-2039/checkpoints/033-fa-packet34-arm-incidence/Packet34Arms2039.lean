import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

/-!
Source candidate. Original V24 (56) and Appendix S.2(3), per-position
arm counts. The same arm incidence proves the owner weight total and
the receiver capacity; this is arithmetic, not a physical packet theorem.
-/
namespace FAHall2039
open scoped BigOperators
set_option Elab.async false

/-- Zero-based bit j owns one arm at each later position v and d-j
arms at its own position.  This applies separately to main and tail. -/
def arm34 (d j v : ℕ) : ℕ :=
  if j<v then 1 else if j=v then d-j else 0

/-- Count the actual arms of bit j over p positions, even when j is not
within the packet. -/
theorem arm34_sum_positions (d j p : ℕ) :
    (∑ v ∈ Finset.range p, arm34 d j v) =
      if j<p then p-j-1+(d-j) else 0 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ,ih]
    unfold arm34
    by_cases h:j<p
    · rw [if_pos h,if_pos (show j<p+1 by omega),if_pos h]
      omega
    · by_cases h₁:j=p
      · rw [if_neg h,if_pos (show j<p+1 by omega),if_neg h,if_pos h₁]
        omega
      · rw [if_neg h,if_neg (show ¬j<p+1 by omega),if_neg h,if_neg h₁]

/-- At most d arms can meet any position.  In the all-chosen case the
bound is exact if the diagonal bit is present, and otherwise m. -/
theorem arm34_sum_bits (d v m : ℕ) (hm:m≤d) :
    (∑ j ∈ Finset.range m, arm34 d j v) = if v<m then d else m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,ih (by omega)]
    unfold arm34
    by_cases h:m<v
    · rw [if_neg (show ¬v<m by omega),if_neg (show ¬v<m+1 by omega),if_pos h]
    · by_cases h₁:m=v
      · rw [if_neg (show ¬v<m by omega),if_pos (show v<m+1 by omega),if_neg h,if_pos h₁]
        omega
      · rw [if_pos (show v<m by omega),if_pos (show v<m+1 by omega),if_neg h,if_neg h₁]
        omega

def slot34 (d m start mask v : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, if mask.testBit (start+j) then arm34 d j v else 0

def selectedWeight34 (d m p start mask : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m,
    if mask.testBit (start+j) then p+d+1-2*(j+1) else 0

theorem slot34_le (d m start mask v : ℕ) (hm:m≤d) :
    slot34 d m start mask v ≤ d := by
  unfold slot34
  calc
    _ ≤ ∑ j ∈ Finset.range m, arm34 d j v := by
      apply Finset.sum_le_sum
      intro j _
      split <;> omega
    _ ≤ d := by
      rw [arm34_sum_bits d v m hm]
      split <;> omega

/-- Count exactly the same original arms by their bits instead of their
positions.  For main take m=d,p=k,start=0; for tail take m=q,p=q,start=d. -/
theorem slot34_total (d m p start mask : ℕ) (hm:m≤d) (hp:m≤p) :
    (∑ v ∈ Finset.range p, slot34 d m start mask v) =
      selectedWeight34 d m p start mask := by
  unfold slot34 selectedWeight34
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have hjm:j<m := Finset.mem_range.mp hj
  by_cases h:mask.testBit (start+j) = true
  · simp only [h,if_true]
    rw [arm34_sum_positions,if_pos (show j<p by omega)]
    omega
  · simp [h]

/-- Either receiver's local number of arms is physically nonnegative and
bounded, and the two exact counts sum to d. -/
theorem slot34_complement (d m start mask v : ℕ) (hm:m≤d) :
    (d-slot34 d m start mask v)+slot34 d m start mask v=d :=
  Nat.sub_add_cancel (slot34_le d m start mask v hm)

#print axioms arm34_sum_positions
#print axioms arm34_sum_bits
#print axioms slot34_le
#print axioms slot34_total
#print axioms slot34_complement
end FAHall2039
