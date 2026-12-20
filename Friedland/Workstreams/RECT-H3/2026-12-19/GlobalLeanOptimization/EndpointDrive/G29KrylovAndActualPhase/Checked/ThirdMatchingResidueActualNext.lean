import Target
import ThirdMatchingResidueNext

namespace RectangularH3.EarlyTransport46
open scoped Nat

theorem matching_residue_actual_next {a b : ℕ} (ha : 4 ≤ a) (hab : a ≤ b) :
    let c := a+b+1
    let L := a+b-2
    let D := L+c
    a*b-expected a b c ≤ (expected a b c / c)*L ↔
      a*b%D ≤ 2 ∨ a*b%D+1 = D := by
  dsimp
  have hl : 6 ≤ a+b-2 := by omega
  have hc : a+b-2+3=a+b+1 := by omega
  have hd : a+b+(a+b+1)-2=(a+b-2)+(a+b+1) := by omega
  simpa only [expected, hc, hd] using matching_residue_generic_next (a*b) (a+b-2) hl

#print axioms matching_residue_actual_next
end RectangularH3.EarlyTransport46
