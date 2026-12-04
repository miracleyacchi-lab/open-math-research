import Std

namespace Erdos1052.TerminalColumns

/-- Heights that fall in one five-valuation column and, in this ordering,
    are at least the successive distinct integers of the required parity. -/
def heightBounds : Nat → List Nat → Prop
  | _, [] => True
  | s, h :: hs => s ≤ h ∧ heightBounds (s+2) hs

/-- The total of the heights exceeds the cost of the smallest possible
    same-parity column. The formulation avoids subtraction at zero length. -/
theorem column_cost (s : Nat) (hs : List Nat) (bound : heightBounds s hs) :
    hs.length^2 + s*hs.length ≤ hs.sum + hs.length := by
  induction hs generalizing s with
  | nil => simp
  | cons h hs ih =>
    have hl : s ≤ h := bound.1
    have ht := ih (s+2) bound.2
    simp only [List.length_cons, List.sum_cons, Nat.pow_succ, Nat.pow_zero, Nat.one_mul,
      Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at ht ⊢
    omega

theorem odd_heights_cost (hs : List Nat) (bound : heightBounds 1 hs) :
    hs.length^2 ≤ hs.sum := by
  have hh := column_cost 1 hs bound
  simp only [Nat.one_mul] at hh
  omega

theorem even_heights_cost (hs : List Nat) (bound : heightBounds 2 hs) :
    hs.length^2 + hs.length ≤ hs.sum := by
  have hh := column_cost 2 hs bound
  omega

#print axioms column_cost
#print axioms odd_heights_cost
#print axioms even_heights_cost
end Erdos1052.TerminalColumns
