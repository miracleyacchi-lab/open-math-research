import G29Literal6070XData
import G29Block01OrdinaryBilinear
import G29Literal607Indices
import G29Block01SharedSmallRows

namespace RectangularH3.External.G29
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem coordX0607 : pointRowX (ordinaryPick01 0 607) = 113 := by
  apply Fin.ext
  change (selectedPoint01 (ordinaryPick01 0 607)).1 = _
  rw [ordinary607_bank0]
  exact congrArg Prod.fst point607_bank0
private theorem seedX0607 : pmAt ((113 : Fin 608).val*72) = 1520327500 := by
  rw [pmAt_advance]
  decide +kernel
private theorem compareX0607 : ∀ i : Fin 24,
    fastX01 1520327500 i.succ -
      (fastX01 (ownerSeed01 0) i.succ / fastX01 (ownerSeed01 0) 0)
        * fastX01 1520327500 0 = (row0X607[i.val]! : Nat) := by
  decide +kernel
theorem factorsX0607 (i : Fin 24) :
    ordinaryXResidue01 0 607 i = (row0X607[i.val]! : Nat) := by
  unfold ordinaryXResidue01
  dsimp only
  simp only [coordX0607, xmod01,
    rawX01_eq_fast _ _ _ (seedX0607),
    rawX01_eq_fast _ _ _ (ownerSeed01_exact 0)]
  exact compareX0607 i



#print axioms factorsX0607
end
end RectangularH3.External.G29
