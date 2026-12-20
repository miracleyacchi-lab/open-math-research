import G29Literal6070YData
import G29Block01OrdinaryBilinear
import G29Literal607Indices
import G29Block01SharedSmallRows

namespace RectangularH3.External.G29
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem coordY0607 : pointRowY (ordinaryPick01 0 607) = 114 := by
  apply Fin.ext
  change (selectedPoint01 (ordinaryPick01 0 607)).2.1 = _
  rw [ordinary607_bank0]
  exact congrArg (fun z => z.2.1) point607_bank0
private theorem seedY0607 : pmAt ((114 : Fin 608).val*72) = 664706797 := by
  rw [pmAt_advance]
  decide +kernel
private theorem compareY0607 : ∀ i : Fin 46,
    fastY01 664706797 i.succ -
      (fastY01 (ownerSeed01 0) i.succ / fastY01 (ownerSeed01 0) 0)
        * fastY01 664706797 0 = (row0Y607[i.val]! : Nat) := by
  decide +kernel
theorem factorsY0607 (i : Fin 46) :
    ordinaryYResidue01 0 607 i = (row0Y607[i.val]! : Nat) := by
  unfold ordinaryYResidue01
  dsimp only
  simp only [coordY0607, ymod01,
    rawY01_eq_fast _ _ _ (seedY0607),
    rawY01_eq_fast _ _ _ (ownerSeed01_exact 0)]
  exact compareY0607 i
#print axioms factorsY0607
end
end RectangularH3.External.G29
