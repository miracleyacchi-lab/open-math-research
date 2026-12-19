import CoreFanCert01W200Inv0
import CoreFanCert01W200Read0
import CoreFanCert01W200Inv1
import CoreFanCert01W200Read1
import CoreFanCert01W200Inv2
import CoreFanCert01W200Read2
import CoreFanCert01W200Inv3
import CoreFanCert01W200Read3
import CoreFanCert01W200Inv4
import CoreFanCert01W200Read4

namespace RectangularH3.FortyEight.SmallWide.Certificate01W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

theorem verifyInv  :
    ∀ i j : Fin 9, corePackedMul200 9 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  have each (b : Fin 5) := show ∀ i : Fin 9, i.val/2=b.val → ∀ j : Fin 9,
    corePackedMul200 9 inverse pivot i.val j.val = if i=j then 1 else 0 from by
    fin_cases b
    · exact inverseBlock0
    · exact inverseBlock1
    · exact inverseBlock2
    · exact inverseBlock3
    · exact inverseBlock4

  intro i j
  exact each ⟨i.val/2,by have h := i.isLt; omega⟩ i rfl j

set_option maxHeartbeats 1000000 in
theorem readback : reduced.submatrix pick col = pivot.matrix := by
  have each (b : Fin 5) := show ∀ i : Fin 9, i.val/2=b.val → ∀ j : Fin 9,
    coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
      (pivot.matrix : Matrix (Fin 9) (Fin 9) (ZMod 1009)) i j from by
    fin_cases b
    · exact receiptBlock0
    · exact receiptBlock1
    · exact receiptBlock2
    · exact receiptBlock3
    · exact receiptBlock4

  apply Matrix.ext
  intro i j
  simp only [Matrix.submatrix_apply, reduced, core_reduced_fast200]
  exact each ⟨i.val/2,by have h := i.isLt; omega⟩ i rfl j

theorem literalReducedRank : Function.Injective reduced.mulVec :=
  core_packed_injective200 reduced pick col pivot inverse readback verifyInv

#print axioms literalReducedRank

end
end RectangularH3.FortyEight.SmallWide.Certificate01W200
