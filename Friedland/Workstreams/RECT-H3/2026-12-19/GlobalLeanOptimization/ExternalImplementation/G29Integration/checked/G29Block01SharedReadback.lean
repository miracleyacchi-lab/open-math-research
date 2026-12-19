import G29Block01Reduced
import G29Block01SharedIndices

namespace RectangularH3.External.G29
noncomputable section
set_option maxRecDepth 8000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

theorem shared01_first_x : pointRowX (607 : Fin 2208) = (120 : Fin 608) := by
  apply Fin.ext
  change (selectedPoint01 (607 : Fin 2208)).1 = 120
  rw [shared01_first_recipe]

theorem shared01_first_y : pointRowY (607 : Fin 2208) = (121 : Fin 608) := by
  apply Fin.ext
  change (selectedPoint01 (607 : Fin 2208)).2.1 = 121
  rw [shared01_first_recipe]

theorem shared01_second_x : pointRowX (608 : Fin 2208) = (121 : Fin 608) := by
  apply Fin.ext
  change (selectedPoint01 (608 : Fin 2208)).1 = 121
  rw [shared01_second_recipe]

theorem shared01_second_y : pointRowY (608 : Fin 2208) = (120 : Fin 608) := by
  apply Fin.ext
  change (selectedPoint01 (608 : Fin 2208)).2.1 = 120
  rw [shared01_second_recipe]

private theorem shared_weight_of (j : Fin 2208) (s t : ℕ)
    (h : selectedPoint01 j = (s,t,[0,1])) (k : Fin 2) :
    literalZMod01 j k = 1 := by
  have hk : k.val = 0 ∨ k.val = 1 := by have := k.isLt; omega
  have hm : k.val ∈ ([0,1] : List ℕ) := by simpa using hk
  simp [literalZMod01,intThird01,axisOfFin2,axisLift01,h,hm]

def shared01_product (k : Fin 2) (x y : Fin 608) (p : Fin 24) (q : Fin 46) : F01 :=
  ((rawX01Int x p.succ : F01) - (xmod01 k p.succ / xmod01 k 0) * (rawX01Int x 0 : F01)) *
  ((rawY01Int y q.succ : F01) - (ymod01 k q.succ / ymod01 k 0) * (rawY01Int y 0 : F01))

theorem shared01_first_entry (k : Fin 2) (p : Fin 24) (q : Fin 46) :
    reducedMod01 (k,p,q) (607 : Fin 2208) = shared01_product k 120 121 p q := by
  rw [reducedMod01_apply, shared_weight_of _ _ _ shared01_first_recipe, mul_one]
  simp only [shared01_product,literalXMod01,literalYMod01,shared01_first_x,shared01_first_y]

theorem shared01_second_entry (k : Fin 2) (p : Fin 24) (q : Fin 46) :
    reducedMod01 (k,p,q) (608 : Fin 2208) = shared01_product k 121 120 p q := by
  rw [reducedMod01_apply, shared_weight_of _ _ _ shared01_second_recipe, mul_one]
  simp only [shared01_product,literalXMod01,literalYMod01,shared01_second_x,shared01_second_y]

#print axioms shared01_first_entry
#print axioms shared01_second_entry
end
end RectangularH3.External.G29
