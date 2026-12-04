import Std

namespace Erdos1052.ClosureGrowth

/-- Even ignoring the new binary abundance factor, one new prime below
    the old binary power makes the normalized abundance grow. -/
theorem smaller_root (x q : Nat) (hq : q < x) :
    q * (x + 1) < x * (q + 1) := by
  simp only [Nat.mul_add, Nat.mul_one, Nat.mul_comm x q]
  omega

/-- When the binary source x+1 is the unique new label and x is a power
    of two at least four, its row adds one dyadic unit. -/
theorem lone_root_numerator (x : Nat) :
    (2*x+1)*(x+2)=2*((x+1)*(x+1))+x := by
  grind

/-- After cancellation in the exceptional smallest binary case, equality
    occurs at a=1 when only the prime 3 has been added. -/
theorem smallest_ratio : (8+1)*(3+1)*2 = 8*3*(2+1) := by decide

#print axioms smaller_root
#print axioms lone_root_numerator
#print axioms smallest_ratio
end Erdos1052.ClosureGrowth
