import Std

namespace Erdos1052.LocalCostEnvelope

/-- A selected list incurs at least the threshold times its size, minus the
    total shortfall at this threshold over all candidate labels. -/
theorem threshold_cost {α : Type} (xs : List α) (pick : α → Bool)
    (cost : α → Nat) (h : Nat) :
    h * (xs.filter pick).length ≤
      ((xs.filter pick).map cost).sum + (xs.map (fun x => h - cost x)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hp : pick x <;> simp [hp, Nat.mul_succ] <;> omega

def units : List Nat :=
  (List.range 1155).filter (fun n => n % 3 != 0 && n % 5 != 0 &&
    n % 7 != 0 && n % 11 != 0)

def charged (n : Nat) : Bool :=
  n % 3 == 0 || n % 5 == 0 || n % 7 == 0 || n % 11 == 0

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- 9/32 of the unit labels cost zero for the singleton exponent,
    and 5/16 incur a cost for either choice of exponent 1 or 2. -/
theorem four_prime_counts :
    units.length = 480 ∧
    (units.filter (fun n => !(charged (n+1)))).length = 135 ∧
    (units.filter (fun n => charged (n+1) && charged (n*n+1))).length = 150 := by
  decide +kernel

#print axioms threshold_cost
#print axioms four_prime_counts
end Erdos1052.LocalCostEnvelope
