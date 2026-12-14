import RectRows
/-! Assemble partial row scans without evaluating the complete rectangular
product in a single kernel reduction. Each row uses the same packed arrays. -/
namespace Friedland.Word.Numeric
namespace Interval

def holds (p : Nat → Bool) (start length : Nat) :=
  scan (fun i => p (start+i)) length

theorem glue (p : Nat → Bool) (start first second : Nat)
    (left : holds p start first = true)
    (right : holds p (start+first) second = true) :
    holds p start (first+second) = true := by
  induction second with
  | zero => exact left
  | succ k ih =>
    unfold holds at right ⊢
    rw [scan, Bool.and_eq_true] at right
    rw [Nat.add_succ, scan, Bool.and_eq_true, ← Nat.add_assoc]
    exact ⟨ih right.1, right.2⟩

theorem close (p : Nat → Bool) (n : Nat) (h : holds p 0 n = true) :
    scan p n = true := by
  simpa only [holds, Nat.zero_add] using h

theorem product (u v w : Nat) (a x y : Array Nat)
    (h : holds (productRow v w a x y) 0 u = true) :
    productCheck u v w a x y = true :=
  close _ _ h

theorem unit (n : Nat) (a x : Array Nat)
    (h : holds (test n a x) 0 n = true) :
    check n a x = true :=
  close _ _ h
#print axioms glue
#print axioms close
#print axioms product
#print axioms unit
end Interval
end Friedland.Word.Numeric
