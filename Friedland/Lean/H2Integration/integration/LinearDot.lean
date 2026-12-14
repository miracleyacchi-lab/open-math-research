import ProductWindow
import Window

/-! Sequential evaluation of packed dot products. Unused or missing entries
are treated exactly as in atRow, including for a row of length zero. -/
namespace Friedland.Word.Numeric.LinearDot

def run (mask r : Nat) : Nat → Nat → List Nat → Nat
  | 0,_,_ => 0
  | n+1,i,xs =>
    entry r i * (xs.head?.getD 0 &&& mask) + run mask r n (i+1) xs.tail

theorem run_add (w : Nat) (x : Array Nat) (r n i : Nat) :
    dot w x r i + run (lanes w 1023) r n i (x.toList.drop i) = dot w x r (i+n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [run, List.head?_drop, Array.getElem?_toList, List.tail_drop, ← Nat.add_assoc]
    have h := ih (i+1)
    rw [dot, Nat.add_right_comm i 1 n, atRow] at h
    exact h

theorem run_eq (w : Nat) (x : Array Nat) (r n : Nat) :
    run (lanes w 1023) r n 0 x.toList = dot w x r n := by
  have h := run_add w x r n 0
  rw [dot, Nat.zero_add, List.drop_zero, Nat.zero_add] at h
  exact h

def row (v w : Nat) (a x y : Array Nat) (i : Nat) :=
  let z := targetBits (y[i]?.getD 0) 0 w + run (lanes w 1023) (a[i]?.getD 0) v 0 x.toList
  z == 1009*((z/1009) &&& lanes w (2^29-1))

theorem row_eq (v w : Nat) (a x y : Array Nat) : row v w a x y = productRow v w a x y := by
  funext i
  unfold row productRow
  rw [run_eq]

theorem product_ok (u v w : Nat) (a x y : Array Nat)
    (h : scan (row v w a x y) u = true) : productCheck u v w a x y = true := by
  rw [row_eq] at h
  exact h

theorem part_ok (v w : Nat) (a x y : Array Nat) (s k : Nat)
    (h : Interval.holds (row v w a x y) s k = true) :
    Interval.holds (productRow v w a x y) s k = true := by
  rw [row_eq] at h
  exact h

def unitRow (n : Nat) (a x : Array Nat) (i : Nat) :=
  let z := (1008 <<< (39*i)) + run (lanes n 1023) (a[i]?.getD 0) n 0 x.toList
  z == 1009*((z/1009) &&& lanes n (2^29-1))

theorem unitRow_eq (n : Nat) (a x : Array Nat) : unitRow n a x = test n a x := by
  funext i
  unfold unitRow test
  rw [run_eq]

theorem unit_ok (n : Nat) (a x : Array Nat)
    (h : scan (unitRow n a x) n = true) : check n a x = true := by
  rw [unitRow_eq] at h
  exact h

theorem window_ok (n : Nat) (a x : Array Nat) (s k : Nat)
    (h : Interval.holds (unitRow n a x) s k = true) : window n a x s k = true := by
  rw [unitRow_eq] at h
  exact h

#print axioms run_add
#print axioms run_eq
#print axioms row_eq
#print axioms product_ok
#print axioms part_ok
#print axioms unitRow_eq
#print axioms unit_ok
#print axioms window_ok
end Friedland.Word.Numeric.LinearDot
