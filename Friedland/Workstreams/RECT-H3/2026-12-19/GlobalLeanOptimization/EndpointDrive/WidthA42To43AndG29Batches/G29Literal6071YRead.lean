import G29Literal6071YData
import G29FastParkMiller
import G29Block01OrdinaryBilinear
import G29Literal607Indices
import G29Block01SharedSmallRows

namespace RectangularH3.External.G29
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem coordY1607 : pointRowY (ordinaryPick01 1 607) = 276 := by
  apply Fin.ext
  change (selectedPoint01 (ordinaryPick01 1 607)).2.1 = _
  rw [ordinary607_bank1]
  exact congrArg (fun z => z.2.1) point607_bank1
private theorem seedY1607 : pmAt ((276 : Fin 608).val*72) = 1767821482 := by
  rw [pmAt_eq_jump]
  decide +kernel
private theorem compareY1607 : ∀ i : Fin 46,
    fastY01 1767821482 i.succ -
      (fastY01 (ownerSeed01 1) i.succ / fastY01 (ownerSeed01 1) 0)
        * fastY01 1767821482 0 = (row1Y607[i.val]! : Nat) := by
  decide +kernel
theorem factorsY1607 (i : Fin 46) :
    ordinaryYResidue01 1 607 i = (row1Y607[i.val]! : Nat) := by
  unfold ordinaryYResidue01
  dsimp only
  simp only [coordY1607, ymod01,
    rawY01_eq_fast _ _ _ (seedY1607),
    rawY01_eq_fast _ _ _ (ownerSeed01_exact 1)]
  exact compareY1607 i
#print axioms factorsY1607
end
end RectangularH3.External.G29
