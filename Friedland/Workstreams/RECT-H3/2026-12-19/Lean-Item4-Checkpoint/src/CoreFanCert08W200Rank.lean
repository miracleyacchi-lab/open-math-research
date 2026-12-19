import CoreFanCert08W200Batch252K0

namespace RectangularH3.FortyEight.SmallWide.Certificate08W200
open Matrix RectangularH3.FortyEight.SmallWide
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

theorem verifyInv  :
    ∀ i j : Fin 8, corePackedMul200 8 inverse pivot i.val j.val = if i=j then 1 else 0 := by
  have each (b : Fin 4) := show ∀ i : Fin 8, i.val/2=b.val → ∀ j : Fin 8,
    corePackedMul200 8 inverse pivot i.val j.val = if i=j then 1 else 0 from by
    fin_cases b
    · exact inverseBlock0
    · exact inverseBlock1
    · exact inverseBlock2
    · exact inverseBlock3

  intro i j
  exact each ⟨i.val/2,by have h := i.isLt; omega⟩ i rfl j

set_option maxHeartbeats 1000000 in
theorem readback : reduced.submatrix pick col = pivot.matrix := by
  have each (b : Fin 4) := show ∀ i : Fin 8, i.val/2=b.val → ∀ j : Fin 8,
    coreReducedFast200 x y (fun i j d => F (i,j) d) extra J (pick i) (col j) =
      (pivot.matrix : Matrix (Fin 8) (Fin 8) (ZMod 1009)) i j from by
    fin_cases b
    · exact receiptBlock0
    · exact receiptBlock1
    · exact receiptBlock2
    · exact receiptBlock3

  apply Matrix.ext
  intro i j
  simp only [Matrix.submatrix_apply, reduced, core_reduced_fast200]
  exact each ⟨i.val/2,by have h := i.isLt; omega⟩ i rfl j

theorem literalReducedRank : Function.Injective reduced.mulVec :=
  core_packed_injective200 reduced pick col pivot inverse readback verifyInv

#print axioms literalReducedRank

end
end RectangularH3.FortyEight.SmallWide.Certificate08W200
