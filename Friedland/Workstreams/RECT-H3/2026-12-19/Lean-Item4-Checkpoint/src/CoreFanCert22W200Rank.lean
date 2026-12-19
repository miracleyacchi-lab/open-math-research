import CoreFanCert22W200Batch252K0
import CoreFanCert22W200Batch252K1
import CoreFanCert22W200Batch252K2
import CoreFanCert22W200Batch252K3
import CoreFanCert22W200Batch252K4
import CoreFanCert22W200Batch252K5

namespace RectangularH3.FortyEight.SmallWide.Certificate22W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

theorem verifyInv  :
    ∀ i j : Fin 48, corePackedMul200 48 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  have each (b : Fin 24) := show ∀ i : Fin 48, i.val/2=b.val → ∀ j : Fin 48,
    corePackedMul200 48 inverse pivot i.val j.val = if i=j then 1 else 0 from by
    fin_cases b
    · exact inverseBlock0
    · exact inverseBlock1
    · exact inverseBlock2
    · exact inverseBlock3
    · exact inverseBlock4
    · exact inverseBlock5
    · exact inverseBlock6
    · exact inverseBlock7
    · exact inverseBlock8
    · exact inverseBlock9
    · exact inverseBlock10
    · exact inverseBlock11
    · exact inverseBlock12
    · exact inverseBlock13
    · exact inverseBlock14
    · exact inverseBlock15
    · exact inverseBlock16
    · exact inverseBlock17
    · exact inverseBlock18
    · exact inverseBlock19
    · exact inverseBlock20
    · exact inverseBlock21
    · exact inverseBlock22
    · exact inverseBlock23

  intro i j
  exact each ⟨i.val/2,by have h := i.isLt; omega⟩ i rfl j

set_option maxHeartbeats 1000000 in
theorem readback : reduced.submatrix pick col = pivot.matrix := by
  have each (b : Fin 24) := show ∀ i : Fin 48, i.val/2=b.val → ∀ j : Fin 48,
    coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
      (pivot.matrix : Matrix (Fin 48) (Fin 48) (ZMod 1009)) i j from by
    fin_cases b
    · exact receiptBlock0
    · exact receiptBlock1
    · exact receiptBlock2
    · exact receiptBlock3
    · exact receiptBlock4
    · exact receiptBlock5
    · exact receiptBlock6
    · exact receiptBlock7
    · exact receiptBlock8
    · exact receiptBlock9
    · exact receiptBlock10
    · exact receiptBlock11
    · exact receiptBlock12
    · exact receiptBlock13
    · exact receiptBlock14
    · exact receiptBlock15
    · exact receiptBlock16
    · exact receiptBlock17
    · exact receiptBlock18
    · exact receiptBlock19
    · exact receiptBlock20
    · exact receiptBlock21
    · exact receiptBlock22
    · exact receiptBlock23

  apply Matrix.ext
  intro i j
  simp only [Matrix.submatrix_apply, reduced, core_reduced_fast200]
  exact each ⟨i.val/2,by have h := i.isLt; omega⟩ i rfl j

theorem literalReducedRank : Function.Injective reduced.mulVec :=
  core_packed_injective200 reduced pick col pivot inverse readback verifyInv

#print axioms literalReducedRank

end
end RectangularH3.FortyEight.SmallWide.Certificate22W200
