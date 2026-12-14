import ColumnBands

/-! For the right inverse, only the band containing i contributes
the negative identity entry at row i. -/
namespace Friedland.Word.Numeric.ColumnBands

def bias (i s k : Nat) :=
  if s ≤ i ∧ i < s+k then 1008 <<< (39*(i-s)) else 0

theorem bias_add (i s k m : Nat) :
    bias i s (k+m) = bias i s k + radix k * bias i (s+k) m := by
  by_cases h : s ≤ i ∧ i < s+k
  · rw [bias, if_pos (by omega), bias, if_pos h, bias, if_neg (by omega), Nat.mul_zero, Nat.add_zero]
  by_cases t : s+k ≤ i ∧ i < s+k+m
  · rw [bias, if_pos (by omega), bias, if_neg h, bias, if_pos t, Nat.zero_add,
        Nat.shiftLeft_eq, Nat.shiftLeft_eq, show i-s = k+(i-(s+k)) by omega,
        Nat.mul_add, Nat.pow_add, radix, Nat.mul_left_comm]
  rw [bias, if_neg (by omega), bias, if_neg h, bias, if_neg t, Nat.mul_zero, Nat.add_zero]

def invRows (n : Nat) (a x : Array Nat) (s k i : Nat) :=
  ok k (bias i s k + total n a x i s k)

theorem invJoin (n : Nat) (a x : Array Nat) (s k m : Nat)
    (h : scan (invRows n a x s k) n = true)
    (t : scan (invRows n a x (s+k) m) n = true) :
    scan (invRows n a x s (k+m)) n = true := by
  refine combine _ _ _ ?_ n h t
  intro i hi ti
  unfold invRows at *
  rw [bias_add, total_add, Nat.add_add_add_comm, ← Nat.mul_add]
  exact merge _ _ _ _ hi ti

theorem scan_of_pointwise (p : Nat → Bool) (n : Nat)
    (h : ∀ i, i < n → p i = true) : scan p n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scan, Bool.and_eq_true]
    exact ⟨ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)⟩

theorem inverse (n : Nat) (a x : Array Nat)
    (h : scan (invRows n a x 0 n) n = true) : check n a x = true := by
  apply LinearDot.unit_ok
  apply scan_of_pointwise
  intro i hi
  have q := at_index _ _ h i hi
  rw [invRows, bias, if_pos (by omega), Nat.sub_zero, total, same] at q
  exact q

#print axioms bias_add
#print axioms invJoin
#print axioms scan_of_pointwise
#print axioms inverse
end Friedland.Word.Numeric.ColumnBands
