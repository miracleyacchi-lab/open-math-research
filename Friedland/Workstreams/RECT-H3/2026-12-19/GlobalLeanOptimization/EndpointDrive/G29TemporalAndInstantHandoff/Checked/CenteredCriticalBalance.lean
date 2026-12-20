import CenteredActualBalance
import Target

namespace RectangularH3.Centered.PhasePrimitive

theorem strict_critical_paired_balance {a b c : ℕ} (hs : Strict a b c) :
    signedPrefix (pairedDiscrepancy a b c (expected a b c)) a = 0 := by
  have ha := hs.first
  have hp : 0<a+b+c-2 := by omega
  have hr : a*b*c ≤ (a+b+c-2)*expected a b c := by
    exact (_root_.ceilDiv_le_iff_le_mul hp).mp le_rfl
  exact actual_paired_total_balance (by omega) (by omega) (by simpa [Nat.mul_comm] using hr)

theorem strict_critical_paired_target_period {a b c : ℕ}
    (hs : Strict a b c) (shift : ℤ) (i : ℕ) :
    let r := expected a b c
    signedPrefix (pairedDiscrepancy a b c r) (i+a/(Nat.gcd a r)+1)+shift =
      signedPrefix (pairedDiscrepancy a b c r) (i+1)+shift := by
  exact pairedCenteredTarget_period (by have := hs.first; omega)
    (strict_critical_paired_balance hs) shift i

#print axioms strict_critical_paired_balance
#print axioms strict_critical_paired_target_period
end RectangularH3.Centered.PhasePrimitive
