import PackedGF2Fast
namespace RectangularH3.FastBinary
open Binary (checkRange slot accum)
def checkSlice (d : Data) (a b c r i : Nat) : Bool :=
    checkRange (fun j =>
      checkRange (fun k =>
        accum (block d a b c i j k) r == 2^(slot b c i j k)) c) b

theorem checkRange_complete {p : Nat → Bool} {n : Nat}
    (h : ∀ i, i < n → p i = true) : checkRange p n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [checkRange,ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),h n (Nat.lt_succ_self n)]
      rfl

theorem check_of_slices {d : Data} {a b c r : Nat}
    (h : ∀ i, i < a → checkSlice d a b c r i = true) :
    check d a b c r = true :=
  checkRange_complete h

theorem slice_step {d : Data} {a b c r n : Nat}
    (h : ∀ i, i < n → checkSlice d a b c r i = true)
    (hn : checkSlice d a b c r n = true) :
    ∀ i, i < n+1 → checkSlice d a b c r i = true := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
  · exact h i hlt
  · exact hn

theorem slice_zero {d : Data} {a b c r : Nat} :
    ∀ i, i < 0 → checkSlice d a b c r i = true :=
  fun i hi => False.elim (Nat.not_lt_zero i hi)

end RectangularH3.FastBinary
