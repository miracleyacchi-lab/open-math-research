import SparseDot
import LinearDot

/-! A zero interval can be discarded before moving along the right operand.
At any chosen depth, nonzero terminal intervals are evaluated by LinearDot.run. -/
namespace Friedland.Word.Numeric.TreeDot

def run (mask r : Nat) : Nat → Nat → Nat → List Nat → Nat
  | 0,s,n,xs => LinearDot.run mask r (n-s) s xs
  | fuel+1,s,n,xs =>
    if Nat.blt (r % (1 <<< (10*n))) (1 <<< (10*s)) then 0
    else
      let k := (s+n)/2
      run mask r fuel s k xs + run mask r fuel k n (xs.drop (k-s))

theorem run_add (w : Nat) (x : Array Nat) (r fuel s n : Nat) (le : s ≤ n) :
    dot w x r s + run (lanes w 1023) r fuel s n (x.toList.drop s) = dot w x r n := by
  induction fuel generalizing s n with
  | zero =>
    rw [run, LinearDot.run_add, Nat.add_sub_of_le le]
  | succ fuel ih =>
    rw [run]
    simp only [Nat.one_shiftLeft, Nat.blt_eq]
    split
    · rename_i h
      exact (Sparse.skip w x r n s le h).symm
    · have h : s ≤ (s+n)/2 := by omega
      rw [List.drop_drop, Nat.add_sub_of_le h, ← Nat.add_assoc, ih s _ h, ih _ _ (by omega)]

theorem run_eq (w : Nat) (x : Array Nat) (r fuel n : Nat) :
    run (lanes w 1023) r fuel 0 n x.toList = dot w x r n := by
  have h := run_add w x r fuel 0 n (Nat.zero_le n)
  rw [dot,Nat.zero_add,List.drop_zero] at h
  exact h

def row (fuel n : Nat) (a x : Array Nat) (i : Nat) : Bool :=
  let z := (1008 <<< (39*i)) + run (lanes n 1023) (a[i]?.getD 0) fuel 0 n x.toList
  z == 1009*((z/1009) &&& lanes n (2^29-1))

theorem row_eq (fuel n : Nat) (a x : Array Nat) : row fuel n a x = test n a x := by
  funext i
  unfold row test
  rw [run_eq]

theorem part_ok (fuel n : Nat) (a x : Array Nat) (s k : Nat)
    (h : Interval.holds (row fuel n a x) s k = true) : window n a x s k = true := by
  rw [row_eq] at h
  exact h

theorem check_ok (fuel n : Nat) (a x : Array Nat)
    (h : scan (row fuel n a x) n = true) : check n a x = true := by
  rw [row_eq] at h
  exact h

#print axioms run_add
#print axioms run_eq
#print axioms row_eq
#print axioms part_ok
#print axioms check_ok
end Friedland.Word.Numeric.TreeDot
