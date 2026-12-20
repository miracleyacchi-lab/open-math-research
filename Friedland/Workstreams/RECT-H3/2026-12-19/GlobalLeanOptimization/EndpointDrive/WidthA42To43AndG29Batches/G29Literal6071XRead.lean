import G29Literal6071XData
import G29FastParkMiller
import G29Block01OrdinaryBilinear
import G29Literal607Indices
import G29Block01SharedSmallRows

namespace RectangularH3.External.G29
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem coordX1607 : pointRowX (ordinaryPick01 1 607) = 275 := by
  apply Fin.ext
  change (selectedPoint01 (ordinaryPick01 1 607)).1 = _
  rw [ordinary607_bank1]
  exact congrArg Prod.fst point607_bank1
private theorem seedX1607 : pmAt ((275 : Fin 608).val*72) = 1828624761 := by
  rw [pmAt_eq_jump]
  decide +kernel
private theorem compareX1607 : ∀ i : Fin 24,
    fastX01 1828624761 i.succ -
      (fastX01 (ownerSeed01 1) i.succ / fastX01 (ownerSeed01 1) 0)
        * fastX01 1828624761 0 = (row1X607[i.val]! : Nat) := by
  decide +kernel
theorem factorsX1607 (i : Fin 24) :
    ordinaryXResidue01 1 607 i = (row1X607[i.val]! : Nat) := by
  unfold ordinaryXResidue01
  dsimp only
  simp only [coordX1607, xmod01,
    rawX01_eq_fast _ _ _ (seedX1607),
    rawX01_eq_fast _ _ _ (ownerSeed01_exact 1)]
  exact compareX1607 i



#print axioms factorsX1607
end
end RectangularH3.External.G29
