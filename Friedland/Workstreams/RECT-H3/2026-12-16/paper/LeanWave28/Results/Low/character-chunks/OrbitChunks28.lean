import OrbitCheck28

namespace RectangularH3.OrbitFixed28
open Binary

/-- Verify a packed bucket in small pieces while keeping every check a
kernel reduction. No single equality has to unfold the entire product. -/
theorem extendRows (p : Nat → Bool) (m n : Nat)
    (left : checkRange p m = true)
    (right : checkRange (fun i => p (m+i)) n = true) :
    checkRange p (m+n) = true := by
  induction n with
  | zero => exact left
  | succ n ih =>
    rw [checkRange,Bool.and_eq_true] at right
    rw [Nat.add_succ,checkRange,Bool.and_eq_true]
    exact ⟨ih right.1, right.2⟩

#print axioms extendRows
end RectangularH3.OrbitFixed28
