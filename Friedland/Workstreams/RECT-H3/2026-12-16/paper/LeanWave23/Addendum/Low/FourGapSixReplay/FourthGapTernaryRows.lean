import PackedGF3
import FastRows

namespace RectangularH3.Ternary
open Binary (slot checkRange)

def thirdSlice (d : Data) (a b c r i : Nat) : Bool :=
  checkRange (fun j => checkRange (fun k =>
    accum (block d a b c i j k) r == (2^(slot b c i j k), 0)) c) b

theorem third_of_slices {d : Data} {a b c r : Nat}
    (h : ∀ i, i<a → thirdSlice d a b c r i=true) :
    check d a b c r=true :=
  RectangularH3.FastBinary.checkRange_complete h

theorem third_slice_zero {d : Data} {a b c r : Nat} :
    ∀ i, i<0 → thirdSlice d a b c r i=true :=
  fun i hi => False.elim (Nat.not_lt_zero i hi)

theorem third_slice_step {d : Data} {a b c r n : Nat}
    (h : ∀ i, i<n → thirdSlice d a b c r i=true)
    (hn : thirdSlice d a b c r n=true) :
    ∀ i, i<n+1 → thirdSlice d a b c r i=true := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
  · exact h i hlt
  · exact hn

#print axioms third_of_slices
end RectangularH3.Ternary
